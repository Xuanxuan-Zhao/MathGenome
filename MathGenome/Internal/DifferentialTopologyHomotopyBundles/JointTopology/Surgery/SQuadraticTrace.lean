import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.SQuadraticBoundaryFaces
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.SQuadraticProductCharts
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.SRim
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Applications.InvarianceDomain
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DGlue
import Batteries.Tactic.OpenPrivate
import Mathlib.Tactic.LinearCombination
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Surgery.SQuadraticTrace
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

noncomputable section
namespace JointTopology.Quadratic
open HandleData QuadraticData Set
open scoped ContDiff
variable {k q : ℕ}

theorem discriminant (z : Plane k q) :
    Real.sqrt (f z ^ 2 + 4 * r z) = ‖z.1‖^2 + ‖z.2‖^2 := by
  rw [show f z ^ 2 + 4 * r z = (‖z.1‖^2 + ‖z.2‖^2)^2 by unfold f r; ring,
    Real.sqrt_sq (by positivity)]

theorem compactBlock (k q : ℕ) (b : ℝ) : IsCompact (block k q b) := by
  have hf : Continuous (@f k q) := by unfold f; fun_prop
  have hr : Continuous (@r k q) := by unfold r; fun_prop
  apply (isCompact_closedBall (0 : Plane k q) (Real.sqrt (Real.sqrt (1 + 4*b)))).of_isClosed_subset
  · exact (isClosed_Icc.preimage hf).inter (isClosed_le hr continuous_const)
  intro z hz
  obtain ⟨⟨hl,hu⟩,hb⟩ := hz
  have h : ‖z.1‖^2 + ‖z.2‖^2 ≤ Real.sqrt (1 + 4*b) := by
    rw [← discriminant]
    apply Real.sqrt_le_sqrt
    nlinarith [mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr hl)]
  rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, max_le_iff]
  exact ⟨Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg ‖z.2‖]),
    Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg ‖z.1‖])⟩

theorem radicand_pos (t : ℝ) {s : ℝ} (hs : 0 < s) :
    0 < (Real.sqrt (t^2 + 4*s) + t)/2 := by
  have h := Real.sqrt_lt_sqrt (sq_nonneg t) (show t^2 < t^2 + 4*s by linarith)
  rw [Real.sqrt_sq_eq_abs] at h
  linarith [neg_le_abs t]

theorem radius_pos (t : ℝ) {s : ℝ} (hs : 0 < s) : 0 < radius t s :=
  Real.sqrt_pos.2 (radicand_pos t hs)

theorem radius_sq (t : ℝ) {s : ℝ} (hs : 0 < s) :
    radius t s ^ 2 = (Real.sqrt (t^2 + 4*s) + t)/2 :=
  Real.sq_sqrt (radicand_pos t hs).le

theorem nonzero {z : Plane k q} (h : 0 < r z) : z.1 ≠ 0 ∧ z.2 ≠ 0 := by
  constructor <;> intro e <;> simp [r,e] at h

theorem recover_coords (z : Plane k q) (hz : 0 < r z) :
    ‖(coords z).1.1‖ = 1 ∧ ‖(coords z).1.2‖ = 1 ∧ recover (coords z) = z := by
  obtain ⟨hx,hy⟩ := nonzero hz
  have x : radius (-f z) (r z) = ‖z.1‖ := by
    unfold radius
    rw [neg_sq, discriminant, show (‖z.1‖^2 + ‖z.2‖^2 + -f z)/2 = ‖z.1‖^2 by unfold f; ring,
      Real.sqrt_sq (norm_nonneg _)]
  have y : radius (f z) (r z) = ‖z.2‖ := by
    unfold radius
    rw [discriminant, show (‖z.1‖^2 + ‖z.2‖^2 + f z)/2 = ‖z.2‖^2 by unfold f; ring,
      Real.sqrt_sq (norm_nonneg _)]
  simp [coords, recover, x, y, norm_smul, smul_smul, hx, hy]

theorem coords_recover (p : Rim k q) (t s : ℝ) (hs : 0 < s) :
    coords (recover (dirs p,t,s)) = (dirs p,t,s) := by
  have x := radius_pos (-t) hs
  have y := radius_pos t hs
  have h := Real.sq_sqrt (show 0 ≤ t^2 + 4*s by positivity)
  simp only [coords, recover, dirs, f, r, norm_smul, Real.norm_eq_abs, abs_of_pos x,
    abs_of_pos y, p.1.property, p.2.property, mul_one, smul_smul, inv_mul_cancel₀ x.ne',
    inv_mul_cancel₀ y.ne', one_smul, radius_sq _ hs, neg_sq, Prod.mk.injEq, true_and]
  constructor
  · ring
  · nlinarith

theorem smooth_coords (k q : ℕ) :
    ContDiffOn ℝ ∞ (@coords k q) {z | 0 < r z} := by
  let U := {z : Plane k q | 0 < r z}
  have a : ContDiffOn ℝ ∞ Prod.fst U := contDiff_fst.contDiffOn
  have b : ContDiffOn ℝ ∞ Prod.snd U := contDiff_snd.contDiffOn
  have x := a.norm ℝ (fun _ h => (nonzero h).1)
  have y := b.norm ℝ (fun _ h => (nonzero h).2)
  exact (((x.inv fun _ h => norm_ne_zero_iff.mpr (nonzero h).1).smul a).prodMk
    ((y.inv fun _ h => norm_ne_zero_iff.mpr (nonzero h).2).smul b)).prodMk
    (((y.pow 2).sub (x.pow 2)).prodMk ((x.pow 2).mul (y.pow 2)))

theorem smooth_radius {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set E} {t s : E → ℝ} (ht : ContDiffOn ℝ ∞ t U) (hs : ContDiffOn ℝ ∞ s U)
    (h : ∀ z ∈ U, 0 < s z) : ContDiffOn ℝ ∞ (fun z => radius (t z) (s z)) U := by
  have H := ((ht.pow 2).add (contDiffOn_const (c := (4:ℝ)) |>.mul hs)).sqrt
    (fun z hz => by have := h z hz; positivity)
  exact ((H.add ht).div_const 2).sqrt (fun z hz => (radicand_pos _ (h z hz)).ne')

theorem smooth_recover (k q : ℕ) :
    ContDiffOn ℝ ∞ (@recover k q) {p | 0 < p.2.2} := by
  let U := {p : Plane k q × ℝ × ℝ | 0 < p.2.2}
  have a : ContDiffOn ℝ ∞ Prod.fst U := contDiff_fst.contDiffOn
  have b : ContDiffOn ℝ ∞ Prod.snd U := contDiff_snd.contDiffOn
  exact ((smooth_radius b.fst.neg b.snd (fun _ h => h)).smul a.fst).prodMk
    ((smooth_radius b.fst b.snd (fun _ h => h)).smul a.snd)

theorem model : modelType :=
  fun k q => ⟨compactBlock k q, smooth_coords k q, smooth_recover k q,
    recover_coords, coords_recover⟩

theorem radius_equation {b : ℝ} (hb : 0 < b) :
    (1 + radius (-1) b ^ 2) * radius (-1) b ^ 2 = b := by
  rw [radius_sq (-1) hb, neg_sq]
  have H := Real.sq_sqrt (show (0:ℝ) ≤ (1:ℝ)^2 + 4*b by positivity)
  linear_combination H / 4

theorem radius_bound {b : ℝ} (hb : 0 < b) (y : V q) :
    (1 + ‖y‖^2) * ‖y‖^2 ≤ b ↔ ‖y‖ ≤ radius (-1) b := by
  have he := radius_equation hb
  have hp := radius_pos (-1) hb
  constructor
  · intro h
    by_contra! hn
    have hlt : radius (-1) b ^ 2 < ‖y‖^2 := by gcongr
    nlinarith [mul_self_le_mul_self (sq_nonneg (radius (-1) b)) hlt.le]
  · intro h
    have hle : ‖y‖^2 ≤ radius (-1) b ^ 2 := by gcongr
    nlinarith [mul_self_le_mul_self (sq_nonneg ‖y‖) hle]

def foot (b : ℝ) (z : Plane k q) : Plane k q :=
  (Real.sqrt (1 + ‖radius (-1) b • z.2‖^2) • z.1, radius (-1) b • z.2)

def unfoot (b : ℝ) (z : Plane k q) : Plane k q :=
  ((Real.sqrt (1 + ‖z.2‖^2))⁻¹ • z.1, (radius (-1) b)⁻¹ • z.2)

theorem foot_smooth (b : ℝ) : ContDiff ℝ ∞ (@foot k q b) := by
  have hv : ContDiff ℝ ∞ (fun z : Plane k q => radius (-1) b • z.2) :=
    (contDiff_const (c := radius (-1) b)).smul contDiff_snd
  exact ((((contDiff_const (c := (1:ℝ))).add (hv.norm_sq ℝ)).sqrt
    (fun _ => by positivity)).smul contDiff_fst).prodMk hv

theorem unfoot_smooth (b : ℝ) : ContDiff ℝ ∞ (@unfoot k q b) := by
  have hv : ContDiff ℝ ∞ (fun z : Plane k q => 1 + ‖z.2‖^2) :=
    contDiff_const.add (contDiff_snd.norm_sq ℝ)
  exact (((hv.sqrt (fun _ => by positivity)).inv (fun _ => by positivity)).smul
    contDiff_fst).prodMk ((contDiff_const (c := (radius (-1) b)⁻¹)).smul contDiff_snd)

theorem unfoot_foot {b : ℝ} (hb : 0 < b) (z : Plane k q) :
    unfoot b (foot b z) = z := by
  have hp := radius_pos (-1) hb
  have hs : 0 < Real.sqrt (1 + ‖radius (-1) b • z.2‖^2) := by positivity
  simp [foot, unfoot, smul_smul, hp.ne', hs.ne']

theorem foot_unfoot {b : ℝ} (hb : 0 < b) (z : Plane k q) :
    foot b (unfoot b z) = z := by
  have hp := radius_pos (-1) hb
  have hs : 0 < Real.sqrt (1 + ‖z.2‖^2) := by positivity
  simp [foot, unfoot, smul_smul, hp.ne', hs.ne']

theorem bottom_range {b : ℝ} (hb : 0 < b) :
    range (@bottom k q b) = {z ∈ block k q b | f z = -1} := by
  ext z
  have hp := radius_pos (-1) hb
  constructor
  · rintro ⟨p,rfl⟩
    let y := radius (-1) b • p.2.val
    have hx : ‖(bottom b p).1‖ ^ 2 = 1 + ‖y‖^2 := by
      change ‖Real.sqrt (1 + ‖y‖^2) • p.1.val‖^2 = _
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
        p.1.property, mul_one, Real.sq_sqrt (by positivity)]
    have e : f (bottom b p) = -1 := by
      unfold f
      rw [hx]
      change ‖y‖^2 - (1 + ‖y‖^2) = -1
      ring
    refine ⟨⟨by rw [e]; constructor <;> norm_num, ?_⟩, e⟩
    unfold r
    rw [hx]
    apply (radius_bound hb y).2
    unfold y
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hp]
    exact mul_le_of_le_one_right hp.le p.2.property
  · rintro ⟨⟨_,hr⟩,hf⟩
    unfold f at hf
    have hx : 1 + ‖z.2‖^2 = ‖z.1‖^2 := by linarith
    have hn : 0 < ‖z.1‖ := by nlinarith [norm_nonneg z.1,sq_nonneg ‖z.2‖]
    have hy : ‖z.2‖ ≤ radius (-1) b := (radius_bound hb z.2).1 (by rw [hx]; exact hr)
    have ha : ‖(unfoot b z).1‖ = 1 := by
      simp [unfoot,hx,Real.sqrt_sq hn.le,norm_smul,hn.ne']
    have hc : ‖(unfoot b z).2‖ ≤ 1 := by
      change ‖(radius (-1) b)⁻¹ • z.2‖ ≤ 1
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hp), inv_mul_le_iff₀ hp,mul_one]
      exact hy
    exact ⟨(⟨_,ha⟩,⟨_,hc⟩),foot_unfoot hb z⟩

theorem top_range {b : ℝ} (hb : 0 < b) :
    range (fun p : Wall q k => (bottom b p).swap) =
      {z ∈ block k q b | f z = 1} := by
  ext z
  have h : (∃ p : Wall q k, (bottom b p).swap = z) ↔
      z.swap ∈ range (@bottom q k b) :=
    exists_congr fun p => by rw [← Prod.swap_inj, Prod.swap_swap]
  change (∃ p : Wall q k, (bottom b p).swap = z) ↔ _
  rw [h,bottom_range hb]
  have hf : f z.swap = -f z := by simp [f]
  have hr : r z.swap = r z := mul_comm _ _
  simp only [mem_ofPred_eq,block,mem_Icc,hf,hr]
  constructor
  · rintro ⟨⟨_,h'⟩,e⟩
    exact ⟨⟨⟨by linarith, by linarith⟩,h'⟩,by linarith⟩
  · rintro ⟨⟨_,h'⟩,e⟩
    exact ⟨⟨⟨by linarith, by linarith⟩,h'⟩,by linarith⟩

theorem rim_bottom {b : ℝ} (hb : 0 < b) (p : Rim k q) :
    bottom b (rim p) = recover (dirs p,-1,b) := by
  have he : Real.sqrt (1 + radius (-1) b ^ 2) = radius 1 b := by
    rw [radius_sq (-1) hb, neg_sq]
    unfold radius
    congr 1
    ring
  simp [bottom,rim,dirs,recover,norm_smul,abs_of_pos (radius_pos (-1) hb),
    p.2.property,he]

open SmoothManifolds.ModelData MorseData
variable {n : ℕ}

def squareH (A : Euclidean n →L[ℝ] V k) : Euclidean n →L[ℝ] Euclidean n →L[ℝ] ℝ :=
  2 • (((ContinuousLinearMap.compL ℝ (Euclidean n) (V k) ℝ).flip A).comp
    ((innerSL ℝ).comp A))

variable (e : Euclidean n ≃L[ℝ] Plane k q)

def hessian : Euclidean n →L[ℝ] Euclidean n →L[ℝ] ℝ :=
  squareH ((ContinuousLinearMap.snd ℝ (V k) (V q)).comp e.toContinuousLinearMap) -
  squareH ((ContinuousLinearMap.fst ℝ (V k) (V q)).comp e.toContinuousLinearMap)

theorem derivative : fderiv ℝ (f ∘ e) = hessian e := by
  let a := (ContinuousLinearMap.fst ℝ (V k) (V q)).comp e.toContinuousLinearMap
  let b := (ContinuousLinearMap.snd ℝ (V k) (V q)).comp e.toContinuousLinearMap
  funext x
  exact ((b.hasFDerivAt (x := x)).norm_sq.sub (a.hasFDerivAt.norm_sq)).fderiv

theorem chartHessian_eq (x : Euclidean n) : chartHessian (f ∘ e) x = hessian e := by
  unfold chartHessian
  rw [derivative]
  exact (hessian e).hasFDerivAt.fderiv

theorem hessian_apply (v w : Euclidean n) :
    hessian e v w = 2 * inner ℝ (e v).2 (e w).2 - 2 * inner ℝ (e v).1 (e w).1 := by
  change (2:ℕ) • inner ℝ (e v).2 (e w).2 - (2:ℕ) • inner ℝ (e v).1 (e w).1 = _
  simp [two_smul,two_mul]

theorem nonsingular : IsNonsingular (hessian e) := by
  intro v hv
  have h := hv (e.symm (-(e v).1,(e v).2))
  rw [hessian_apply,e.apply_symm_apply] at h
  simp only [inner_neg_right,real_inner_self_eq_norm_sq] at h
  apply e.injective
  rw [map_zero]
  apply Prod.ext
  · exact norm_eq_zero.mp (by change ‖(e v).1‖ = 0; nlinarith [sq_nonneg ‖(e v).2‖])
  · exact norm_eq_zero.mp (by change ‖(e v).2‖ = 0; nlinarith [sq_nonneg ‖(e v).1‖])

theorem critical_iff (x : Euclidean n) : fderiv ℝ (f ∘ e) x = 0 ↔ x = 0 := by
  rw [derivative]
  exact ⟨fun h => nonsingular e x (fun w => by rw [h]; rfl),fun h => h ▸ map_zero _⟩


theorem index_eq : negativeIndex (hessian e) = k := by
  let S := {d : ℕ | ∃ W : Submodule ℝ (Euclidean n), Module.finrank ℝ W = d ∧
    ∀ v ∈ W, v ≠ 0 → hessian e v v < 0}
  have dim : Module.finrank ℝ (V k) = k := by simp [V]
  have hk : k ∈ S := by
    let i := e.symm.toLinearEquiv.toLinearMap.comp (LinearMap.inl ℝ (V k) (V q))
    have hi : Function.Injective i := fun _ _ h =>
      congrArg Prod.fst (e.symm.injective h)
    refine ⟨i.range,(LinearEquiv.ofInjective i hi).finrank_eq.symm.trans dim,?_⟩
    rintro _ ⟨v,rfl⟩ hn
    have hv : v ≠ 0 := by intro h; exact hn (by rw [h,map_zero])
    have he : e (i v) = (v,0) := e.apply_symm_apply _
    rw [hessian_apply,he]
    simp only [real_inner_self_eq_norm_sq,norm_zero]
    nlinarith [sq_pos_of_pos (norm_pos_iff.mpr hv)]
  have hu : ∀ d ∈ S, d ≤ k := by
    rintro _ ⟨W,rfl,hW⟩
    let P := ((LinearMap.fst ℝ (V k) (V q)).comp e.toLinearEquiv.toLinearMap).comp W.subtype
    have hP : Function.Injective P := by
      apply LinearMap.ker_eq_bot.mp
      apply LinearMap.ker_eq_bot'.mpr
      intro v hv
      change (e v.val).1 = 0 at hv
      apply Subtype.ext
      change v.val = 0
      by_contra hn
      have hh := hW _ v.property hn
      rw [hessian_apply,hv,real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq,norm_zero] at hh
      nlinarith [sq_nonneg ‖(e v.val).2‖]
    exact (LinearMap.finrank_le_finrank_of_injective hP).trans_eq dim
  exact le_antisymm (csSup_le ⟨k,hk⟩ hu) (le_csSup ⟨k,hu⟩ hk)

theorem modelChart {X : Type*} [TopologicalSpace X] {kind : SmoothManifolds.ModelKind}
    (A : Manifold n kind X) (g : X → ℝ) (x : X) (c : ModelChart n kind X)
    (hc : IsChartExtension A g x c (f ∘ e)) (hx : (c x).val = 0) :
    IsNondegenerateCritical A g x ∧ HasIndex A g x k := by
  have h : HasHessianIn A g x c (f ∘ e) (hessian e) :=
    ⟨⟨hc,(critical_iff e _).mpr hx⟩,(chartHessian_eq e _).symm⟩
  exact ⟨⟨_,_,_,h,nonsingular e⟩,⟨_,_,_,h,index_eq e⟩⟩

end JointTopology.Quadratic

namespace JointTopology.Quadratic
open HandleData SurgeryData QuadraticData Set Topology
open private join rel closedRel separated from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DGlue
universe u
variable {k q d : ℕ} {L : Closed.{u} d} {b : ℝ}

abbrev Belt (k q : ℕ) := Rim k q × Time

def blockSide (hb : 0 < b) (p : Belt k q) : block k q b :=
  ⟨recover (dirs p.1,p.2.val,b), by
    have h := congrArg Prod.snd (coords_recover p.1 p.2.val b hb)
    have he : f (recover (dirs p.1,p.2.val,b)) = p.2.val := congrArg Prod.fst h
    exact ⟨by rw [he]; exact p.2.property, (congrArg Prod.snd h).le⟩⟩

def cylSide (a : Framing L k q) (p : Belt k q) : complement a × Time :=
  (⟨a.a (rim p.1),by
    rintro ⟨w,hw,h⟩
    have e := a.emb.injective h
    subst w
    simp [rim,p.1.2.property] at hw⟩,p.2)

theorem injBlock (hb : 0 < b) : Function.Injective (@blockSide k q b hb) := by
  intro x y h
  have e := congrArg (fun z : block k q b => coords z.val) h
  change coords (recover (dirs x.1,x.2.val,b)) = coords (recover (dirs y.1,y.2.val,b)) at e
  rw [coords_recover _ _ _ hb,coords_recover _ _ _ hb] at e
  exact Prod.ext (Prod.ext (Subtype.ext (congrArg (fun z => z.1.1) e))
    (Subtype.ext (congrArg (fun z => z.1.2) e))) (Subtype.ext (congrArg (fun z => z.2.1) e))

theorem injCyl (a : Framing L k q) : Function.Injective (cylSide a) := by
  intro x y h
  have e : rim x.1 = rim y.1 := a.emb.injective (congrArg (fun z => z.1.val) h)
  exact Prod.ext (Prod.ext (congrArg (@Prod.fst (Sphere k) (Disk q)) e)
    (Subtype.ext (congrArg (fun z => z.2.val) e))) ((congrArg (@Prod.snd (complement a) Time) h))

theorem contBlock (hb : 0 < b) : Continuous (@blockSide k q b hb) := by
  apply Continuous.subtype_mk
  apply (smooth_recover k q).continuousOn.comp_continuous
  · unfold dirs
    fun_prop
  · exact fun _ => hb

theorem contCyl (a : Framing L k q) : Continuous (cylSide a) := by
  apply Continuous.prodMk _ continuous_snd
  apply Continuous.subtype_mk
  apply a.emb.continuous.comp
  unfold rim
  fun_prop

theorem sphereCompact (n : ℕ) : CompactSpace (Sphere n) := by
  apply isCompact_iff_compactSpace.mp
  have h := isCompact_sphere (0 : V n) 1
  simp only [Metric.sphere,dist_zero_right] at h
  exact h

variable (a : Framing L k q) (hb : 0 < b)
abbrev Left (k q : ℕ) (b : ℝ) := ULift.{u} (block k q b)
abbrev Right (a : Framing L k q) := complement a × Time

def li : ULift.{u} (Belt k q) → Left.{u} k q b :=
  ULift.up ∘ blockSide hb ∘ ULift.down
def ri : ULift.{u} (Belt k q) → Right a := cylSide a ∘ ULift.down

def relation : Setoid (Left.{u} k q b ⊕ Right a) :=
  join (li hb) (ri a)
    (Homeomorph.ulift.symm.injective.comp ((injBlock hb).comp Homeomorph.ulift.injective))
    ((injCyl a).comp Homeomorph.ulift.injective)

abbrev Space := Quotient (relation a hb)
def inside (z : block k q b) : Space a hb := Quotient.mk _ (.inl (.up z))
def outside (p : Right a) : Space a hb := Quotient.mk _ (.inr p)

theorem meet (z : block k q b) (p : Right a) :
    inside a hb z = outside a hb p ↔ ∃ u : Rim k q,
      z.val = recover (dirs u,p.2.val,b) ∧ p.1.val = a.a (rim u) := by
  unfold inside outside
  rw [Quotient.eq]
  change (∃ w : ULift.{u} (Belt k q), li hb w = .up z ∧ ri a w = p) ↔ _
  constructor
  · rintro ⟨⟨w⟩,h,rfl⟩
    exact ⟨w.1,congrArg (fun x => x.down.val) h.symm,rfl⟩
  · rintro ⟨u,h,g⟩
    exact ⟨.up (u,p.2),congrArg ULift.up (Subtype.ext h.symm),Prod.ext (Subtype.ext g.symm) rfl⟩

theorem quotient : IsQuotientMap (Sum.elim (inside a hb) (outside a hb)) := by
  let e := (Homeomorph.ulift.symm : block k q b ≃ₜ Left.{u} k q b).sumCongr
    (Homeomorph.refl (Right a))
  have h : IsQuotientMap (Quotient.mk (relation a hb)) := isQuotientMap_quotient_mk'
  convert h.comp e.isQuotientMap using 1
  funext x
  cases x <;> rfl

theorem compactSpace [CompactSpace (complement a)] : CompactSpace (Space a hb) := by
  have := isCompact_iff_compactSpace.mp (compactBlock k q b)
  infer_instance

theorem hausdorff [CompactSpace (complement a)] : T2Space (Space a hb) := by
  have := L.smooth.topologicalManifold.hausdorff
  have := isCompact_iff_compactSpace.mp (compactBlock k q b)
  have := sphereCompact k
  have := sphereCompact q
  have hq : IsQuotientMap (Quotient.mk (relation a hb)) := isQuotientMap_quotient_mk'
  apply separated hq
  have hl : Continuous (li (k := k) (q := q) hb : ULift.{u} (Belt k q) → _) :=
    Homeomorph.ulift.symm.continuous.comp ((contBlock hb).comp Homeomorph.ulift.continuous)
  have hr : Continuous (ri a) := (contCyl a).comp Homeomorph.ulift.continuous
  convert closedRel _ _ hl hr using 1
  ext p
  exact Quotient.eq

theorem insideEmbedding [CompactSpace (complement a)] : IsEmbedding (inside a hb) := by
  have := hausdorff a hb
  have := isCompact_iff_compactSpace.mp (compactBlock k q b)
  have h : Continuous (inside a hb) := (quotient a hb).continuous.comp continuous_inl
  exact (h.isClosedEmbedding fun _ _ e => congrArg ULift.down
    (show ULift.up _ = ULift.up _ from Quotient.exact e)).toIsEmbedding

theorem outsideEmbedding [CompactSpace (complement a)] : IsEmbedding (outside a hb) := by
  have := hausdorff a hb
  have h : Continuous (outside a hb) := (quotient a hb).continuous.comp continuous_inr
  exact (h.isClosedEmbedding fun _ _ e => Quotient.exact e).toIsEmbedding

theorem sideHeight (w : ULift.{u} (Belt k q)) :
    f (li hb w).down.val = (ri a w).2.val :=
  congrArg (fun z => z.2.1) (coords_recover w.down.1 w.down.2.val b hb)

def height : Space a hb → ℝ :=
  Quotient.lift (Sum.elim (fun z : Left.{u} k q b => f z.down.val)
    (fun p : Right a => p.2.val)) (by
      rintro (x|x) (y|y) h
      · change x = y at h
        rw [h]
      · change ∃ w, li hb w = x ∧ ri a w = y at h
        obtain ⟨w,rfl,rfl⟩ := h
        exact sideHeight a hb w
      · change ∃ w, li hb w = y ∧ ri a w = x at h
        obtain ⟨w,rfl,rfl⟩ := h
        exact (sideHeight a hb w).symm
      · change x = y at h
        rw [h])

@[simp] theorem onBlock (z : block k q b) : height a hb (inside a hb z) = f z.val := rfl
@[simp] theorem onCylinder (p : Right a) : height a hb (outside a hb p) = p.2.val := rfl

theorem continuous_height : Continuous (height a hb) := by
  apply (quotient a hb).continuous_iff.mpr
  rw [show height a hb ∘ Sum.elim (inside a hb) (outside a hb) =
    Sum.elim (fun z : block k q b => f z.val) (fun p : Right a => p.2.val) by
      funext x; cases x <;> rfl]
  apply Continuous.sumElim
  · unfold f
    fun_prop
  · fun_prop

end JointTopology.Quadratic
namespace JointTopology.Quadratic
open HandleData SurgeryData QuadraticData Set Topology SmoothManifolds.ModelData
universe u
variable {k q d : ℕ} {L : Closed.{u} d}

theorem openRange {U : Set (Plane k q)} (ho : IsOpen U) (dim : k + q = d + 1)
    (g : U → ℝ × Euclidean d) (hc : Continuous g) (hi : Function.Injective g) :
    IsOpen (range g) := by
  let e : Plane k q ≃ₜ V (d+1) :=
    (ContinuousLinearEquiv.ofFinrankEq (𝕜 := ℝ) (E := Plane k q) (F := V (d+1))
      (by simp [QuadraticData.Plane,V,Module.finrank_prod,dim])).toHomeomorph
  let j : (ℝ × Euclidean d) ≃ₜ V (d+1) :=
    (ContinuousLinearEquiv.ofFinrankEq (𝕜 := ℝ) (E := ℝ × Euclidean d) (F := V (d+1))
      (by simp [Euclidean,V,Module.finrank_prod,add_comm])).toHomeomorph
  have h := (P202.InvarianceDomain.invarianceDomain (d+1) (by omega) _
    (e.isOpenMap _ ho) (j ∘ g ∘ (e.image U).symm)
    (j.continuous.comp (hc.comp (e.image U).symm.continuous))
    (j.injective.comp (hi.comp (e.image U).symm.injective))).2.1
  convert h.preimage j.continuous using 1
  ext x
  constructor
  · rintro ⟨y,rfl⟩
    exact ⟨e.image U y, by simp⟩
  · rintro ⟨y,hy⟩
    exact ⟨_,j.injective hy⟩

open RimData
variable {R : ℝ}

def tube (k q : ℕ) (R : ℝ) := {z : Plane k q | z.1 ≠ 0 ∧ ‖z.2‖ < R}

theorem openTube : IsOpen (tube k q R) :=
  (isOpen_ne_fun continuous_fst continuous_const).inter
    (isOpen_lt continuous_snd.norm continuous_const)

def project (z : tube k q R) : Wide k q R :=
  (⟨‖z.val.1‖⁻¹ • z.val.1,by
    simp [norm_smul,norm_ne_zero_iff.mpr z.property.1]⟩,
    ⟨z.val.2,z.property.2.le⟩)

theorem continuous_project : Continuous (@project k q R) := by
  have hc : Continuous (fun z : tube k q R => z.val.1) := continuous_subtype_val.fst
  exact (((hc.norm.inv₀ (fun z => norm_ne_zero_iff.mpr z.property.1)).smul hc).subtype_mk _).prodMk
    (continuous_subtype_val.snd.subtype_mk _)

theorem project_inj (x y : tube k q R) (h : ‖x.val.1‖ = ‖y.val.1‖)
    (e : project x = project y) : x = y := by
  have he : ‖x.val.1‖⁻¹ • x.val.1 = ‖y.val.1‖⁻¹ • y.val.1 :=
    congrArg (fun p => p.1.val) e
  rw [h] at he
  exact Subtype.ext (Prod.ext (smul_right_injective (V k)
    (inv_ne_zero (norm_ne_zero_iff.mpr y.property.1)) he) (congrArg (fun p => p.2.val) e))

theorem openWide (L : Closed.{u} d) (dim : k + q = d + 1) (a : Wide k q R → L.X) (emb : IsEmbedding a) :
    IsOpen (a '' {p | ‖p.2.val‖ < R}) := by
  apply isOpen_iff_mem_nhds.mpr
  rintro _ ⟨p,hp,rfl⟩
  obtain ⟨c,hc,hx⟩ := L.smooth.smoothStructure.property.1.1 (a p)
  let G := a ∘ (@project k q R)
  have hg : Continuous G := emb.continuous.comp continuous_project
  let U := Subtype.val '' (G ⁻¹' c.source)
  have ho : IsOpen U := openTube.isOpenMap_subtype_val _ (c.open_source.preimage hg)
  have ht : U ⊆ tube k q R := by rintro _ ⟨z,_,rfl⟩; exact z.property
  let i := Set.inclusion ht
  have hs : ∀ z : U, G (i z) ∈ c.source := by
    rintro ⟨_,z,hz,rfl⟩
    exact hz
  let H : U → ℝ × Euclidean d := fun z => (‖z.val.1‖,(c (G (i z))).val)
  have hH : Continuous H := by
    refine continuous_subtype_val.fst.norm.prodMk (continuous_subtype_val.comp ?_)
    exact c.continuousOn.comp_continuous (hg.comp (continuous_inclusion ht)) hs
  have hin : Function.Injective H := by
    intro x y h
    have he : c (G (i x)) = c (G (i y)) := Subtype.ext (congrArg Prod.snd h)
    have ee := project_inj (i x) (i y) (congrArg Prod.fst h)
      (emb.injective (c.injOn (hs x) (hs y) he))
    exact Set.inclusion_injective ht ee
  have hV := isOpenMap_snd _ (openRange ho dim H hH hin)
  let z : tube k q R := ⟨(p.1.val,p.2.val),norm_ne_zero_iff.mp (by rw [p.1.property];norm_num),hp⟩
  have hz : project z = p := by
    apply Prod.ext
    · apply Subtype.ext
      change ‖p.1.val‖⁻¹ • p.1.val = p.1.val
      simp [p.1.property]
    · rfl
  have hm : z.val ∈ U := ⟨z,show G z ∈ c.source by unfold G; simp [hz,hx],rfl⟩
  have hm' : (c (a p)).val ∈ Prod.snd '' range H :=
    ⟨_,⟨⟨_,hm⟩,rfl⟩,congrArg (fun w => (c (a w)).val) hz⟩
  have ct := continuous_subtype_val.continuousAt.comp (c.continuousAt hx)
  filter_upwards [c.open_source.mem_nhds hx,ct.preimage_mem_nhds (hV.mem_nhds hm')]
    with y hy he
  obtain ⟨_,⟨w,rfl⟩,hw⟩ := he
  exact ⟨project (i w),(i w).property.2,c.injOn (hs w) hy (Subtype.ext hw)⟩


theorem openImage (a : Framing L k q) :
    IsOpen (a.a '' {p | ‖p.2.val‖ < 1}) :=
  openWide L a.dim a.a a.emb

instance compactComplement (a : Framing L k q) : CompactSpace (complement a) := by
  have := L.closed.1
  exact isCompact_iff_compactSpace.mp (openImage a).isClosed_compl.isCompact
end JointTopology.Quadratic

namespace JointTopology.Quadratic
open HandleData SurgeryData QuadraticData Set Topology
universe u
variable {k q d : ℕ} {L : Closed.{u} d} {b : ℝ}

theorem topologicalTrace (a : Framing L k q) (hb : 0 < b) :
    CompactSpace (Space a hb) ∧ T2Space (Space a hb) ∧ IsEmbedding (inside a hb) ∧
      IsEmbedding (outside a hb) ∧ IsQuotientMap (Sum.elim (inside a hb) (outside a hb)) ∧
      Continuous (height a hb) :=
  ⟨compactSpace a hb, hausdorff a hb, insideEmbedding a hb, outsideEmbedding a hb,
    quotient a hb, continuous_height a hb⟩

def low (hb : 0 < b) (p : Wall k q) : block k q b :=
  ⟨bottom b p, ((bottom_range hb ▸ (mem_range_self p : bottom b p ∈ range (@bottom k q b))) :
    bottom b p ∈ {z ∈ block k q b | f z = -1}).1⟩

def high (hb : 0 < b) (p : Wall q k) : block k q b :=
  ⟨(bottom b p).swap, (show (bottom b p).swap ∈ {z ∈ block k q b | f z = 1} by
    rw [← top_range hb]; exact ⟨p,rfl⟩).1⟩

theorem bottom_injective (hb : 0 < b) : Function.Injective (@bottom k q b) := by
  intro x y h
  have hv := congrArg (unfoot b) h
  change unfoot b (foot b (x.1.val,x.2.val)) = unfoot b (foot b (y.1.val,y.2.val)) at hv
  rw [unfoot_foot hb,unfoot_foot hb] at hv
  exact Prod.ext (Subtype.ext (congrArg Prod.fst hv)) (Subtype.ext (congrArg Prod.snd hv))

theorem bottom_continuous (b : ℝ) : Continuous (@bottom k q b) := by
  change Continuous ((@foot k q b) ∘ fun p : Wall k q => (p.1.val,p.2.val))
  exact (@foot_smooth k q b).continuous.comp
    ((continuous_subtype_val.comp continuous_fst).prodMk (continuous_subtype_val.comp continuous_snd))

def start : Time := ⟨-1,le_rfl,by norm_num⟩
def finish : Time := ⟨1,by norm_num,le_rfl⟩

variable (a : Framing L k q) (hb : 0 < b)

theorem meetLow (w : Wall k q) (x : complement a) :
    inside a hb (low hb w) = outside a hb (x,start) ↔ a.a w = x.val := by
  rw [meet]
  constructor
  · rintro ⟨u,h,he⟩
    have ew : w = rim u := bottom_injective hb (h.trans (rim_bottom hb u).symm)
    rw [ew,he]
  · intro h
    have hn : ‖w.2.val‖ = 1 := le_antisymm w.2.property
      (le_of_not_gt (fun hl => x.property ⟨w,hl,h⟩))
    let u : Rim k q := (w.1,⟨w.2.val,hn⟩)
    exact ⟨u,rim_bottom hb u,h.symm⟩

theorem meetHigh (w : Wall q k) (x : complement a) :
    inside a hb (high hb w) = outside a hb (x,finish) ↔
      ∃ u : Rim k q, x.val = a.a (rim u) ∧ w = rim u.swap := by
  have eq (u : Rim k q) :
      (bottom b (rim u.swap)).swap = recover (dirs u,finish.val,b) := by
    rw [rim_bottom hb]
    simp [recover,dirs,finish]
  rw [meet]
  constructor
  · rintro ⟨u,h,he⟩
    exact ⟨u,he,bottom_injective hb (Prod.swap_injective (h.trans (eq u).symm))⟩
  · rintro ⟨u,he,rfl⟩
    exact ⟨u,eq u,he⟩

theorem levelCover {t : Time} {X : Type} (j : X → block k q b)
    (hj : range (Subtype.val ∘ j) = {z ∈ block k q b | f z = t.val}) :
    {z | height a hb z = t.val} =
      range (inside a hb ∘ j) ∪ range (fun x => outside a hb (x,t)) := by
  ext z
  constructor
  · intro hz
    obtain ⟨w,rfl⟩ := (quotient a hb).surjective z
    rcases w with w|⟨x,s⟩
    · obtain ⟨p,hp⟩ := show w.val ∈ range (Subtype.val ∘ j) by
        rw [hj]; exact ⟨w.property,hz⟩
      exact Or.inl ⟨p,congrArg (inside a hb) (Subtype.ext hp)⟩
    · have h : s = t := Subtype.ext hz
      subst s
      exact Or.inr ⟨x,rfl⟩
  · rintro (⟨w,rfl⟩|⟨x,rfl⟩)
    · have h : (j w).val ∈ range (Subtype.val ∘ j) := ⟨w,rfl⟩
      rw [hj] at h
      exact h.2
    · rfl

theorem lowerLevel :
    {z | height a hb z = -1} = range (inside a hb ∘ low hb) ∪
      range (fun x => outside a hb (x,start)) :=
  levelCover a hb (t := start) (low hb) (bottom_range hb)

theorem upperLevel :
    {z | height a hb z = 1} = range (inside a hb ∘ high hb) ∪
      range (fun x => outside a hb (x,finish)) :=
  levelCover a hb (t := finish) (high hb) (top_range hb)

end JointTopology.Quadratic

namespace JointTopology.Quadratic
open HandleData SurgeryData QuadraticData Set Topology
universe u
variable {k q d : ℕ} {L : Closed.{u} d} {b : ℝ}

theorem diskCompact (n : ℕ) : CompactSpace (Disk n) := by
  apply isCompact_iff_compactSpace.mp
  have h := isCompact_closedBall (0 : V n) 1
  simp only [Metric.closedBall,dist_zero_right] at h
  exact h

variable (a : Framing L k q) (hb : 0 < b)

def cutMap : Wall k q ⊕ complement a → L.X := Sum.elim a.a Subtype.val

theorem cutQuotient : IsQuotientMap (cutMap a) := by
  have := L.smooth.topologicalManifold.hausdorff
  have := sphereCompact k
  have := diskCompact q
  have hc : Continuous (cutMap a) := a.emb.continuous.sumElim continuous_subtype_val
  apply hc.isClosedMap.isQuotientMap hc
  intro x
  by_cases h : x ∈ a.a '' {p | ‖p.2.val‖ < 1}
  · obtain ⟨w,_,rfl⟩ := h
    exact ⟨.inl w,rfl⟩
  exact ⟨.inr ⟨x,h⟩,rfl⟩

def footMap : Wall k q ⊕ complement a → Space a hb :=
  Sum.elim (inside a hb ∘ low hb) (fun x => outside a hb (x,start))

theorem footContinuous : Continuous (footMap a hb) :=
  ((insideEmbedding a hb).continuous.comp
    ((@bottom_continuous k q b).subtype_mk _)).sumElim
    ((outsideEmbedding a hb).continuous.comp (continuous_id.prodMk continuous_const))

theorem foot_eq (x y : Wall k q ⊕ complement a) :
    footMap a hb x = footMap a hb y ↔ cutMap a x = cutMap a y := by
  rcases x with x|x <;> rcases y with y|y
  · constructor
    · intro h
      have e : low hb x = low hb y := (insideEmbedding a hb).injective h
      exact congrArg a.a (bottom_injective hb (congrArg Subtype.val e))
    · intro h
      rw [show x = y from a.emb.injective h]
  · exact meetLow a hb x y
  · exact eq_comm.trans ((meetLow a hb y x).trans eq_comm)
  · constructor
    · intro h
      have e : (x,start) = (y,start) := (outsideEmbedding a hb).injective h
      exact congrArg (fun p => p.1.val) e
    · intro h
      rw [show x = y from Subtype.ext h]

def incoming (x : L.X) : Space a hb :=
  footMap a hb ((cutQuotient a).surjective x).choose

theorem incoming_cut (w : Wall k q ⊕ complement a) :
    incoming a hb (cutMap a w) = footMap a hb w :=
  (foot_eq a hb _ _).mpr ((cutQuotient a).surjective _).choose_spec

theorem incomingEmbedding : IsEmbedding (incoming a hb) := by
  have := L.closed.1
  have := hausdorff a hb
  have hc : Continuous (incoming a hb) := (cutQuotient a).continuous_iff.mpr (by
    rw [show incoming a hb ∘ cutMap a = footMap a hb from funext (incoming_cut a hb)]
    exact footContinuous a hb)
  refine (hc.isClosedEmbedding ?_).toIsEmbedding
  intro x y
  obtain ⟨v,rfl⟩ := (cutQuotient a).surjective x
  obtain ⟨w,rfl⟩ := (cutQuotient a).surjective y
  rw [incoming_cut,incoming_cut]
  exact (foot_eq a hb v w).mp

theorem incomingRange : range (incoming a hb) = {z | height a hb z = -1} := by
  rw [lowerLevel]
  ext z
  constructor
  · rintro ⟨x,rfl⟩
    obtain ⟨w,rfl⟩ := (cutQuotient a).surjective x
    rw [incoming_cut]
    rcases w with w|w
    · exact Or.inl ⟨w,rfl⟩
    · exact Or.inr ⟨w,rfl⟩
  · rintro (⟨x,rfl⟩|⟨x,rfl⟩)
    · exact ⟨_,incoming_cut a hb (.inl x)⟩
    · exact ⟨_,incoming_cut a hb (.inr x)⟩

abbrev Upper := {z : Space a hb // height a hb z = 1}

def keep (x : complement a) : Upper a hb := ⟨outside a hb (x,finish),rfl⟩
def insertWall (w : Wall q k) : Upper a hb :=
  ⟨inside a hb (high hb w), (show (bottom b w).swap ∈ {z ∈ block k q b | f z = 1} by
    rw [← top_range hb]; exact ⟨w,rfl⟩).2⟩

theorem replacementTopology :
    CompactSpace (Upper a hb) ∧ IsEmbedding (keep a hb) ∧ IsEmbedding (insertWall a hb) ∧
    IsQuotientMap (Sum.elim (keep a hb) (insertWall a hb)) ∧
    ∀ x y, keep a hb x = insertWall a hb y ↔
      ∃ u : Rim k q, x.val = a.a (rim u) ∧ y = rim u.swap := by
  have := compactSpace a hb
  have := hausdorff a hb
  have := sphereCompact q
  have := diskCompact k
  have ck : Continuous (keep a hb) :=
    ((outsideEmbedding a hb).continuous.comp (continuous_id.prodMk continuous_const)).subtype_mk _
  have ci : Continuous (insertWall a hb) :=
    ((insideEmbedding a hb).continuous.comp
      ((continuous_swap.comp (@bottom_continuous q k b)).subtype_mk _)).subtype_mk _
  refine ⟨isCompact_iff_compactSpace.mp
    (isClosed_eq (continuous_height a hb) (continuous_const (y := (1:ℝ)))).isCompact,
    (ck.isClosedEmbedding ?_).toIsEmbedding,(ci.isClosedEmbedding ?_).toIsEmbedding,
    (ck.sumElim ci).isClosedMap.isQuotientMap (ck.sumElim ci) ?_,?_⟩
  · intro x y h
    have e : (x,finish) = (y,finish) :=
      (outsideEmbedding a hb).injective (congrArg Subtype.val h)
    exact congrArg Prod.fst e
  · intro x y h
    have e : high hb x = high hb y :=
      (insideEmbedding a hb).injective (congrArg Subtype.val h)
    exact bottom_injective hb (Prod.swap_injective (congrArg Subtype.val e))
  · intro z
    have hz : z.val ∈ {y | height a hb y = 1} := z.property
    rw [upperLevel] at hz
    rcases hz with ⟨w,hw⟩|⟨w,hw⟩
    · exact ⟨.inr w,Subtype.ext hw⟩
    · exact ⟨.inl w,Subtype.ext hw⟩
  · intro x y
    rw [eq_comm,Subtype.ext_iff]
    exact meetHigh a hb y x

end JointTopology.Quadratic

namespace JointTopology.Quadratic
open HandleData SurgeryData QuadraticData RimData Set Topology Surgery.Radial
open scoped ContDiff
universe u
variable {k q d : ℕ} {L : Closed.{u} d} {b w R : ℝ}

def scale (b s : ℝ) : ℝ := radius (-1) (b+s) / radius (-1) b

def shift (b t : ℝ) : ℝ :=
  (1 + (radius (-1) b * t)^2) * (radius (-1) b * t)^2 - b

theorem scale_zero (hb : 0 < b) : scale b 0 = 1 := by
  simp [scale, (radius_pos (-1) hb).ne']

theorem scale_pos (hb : 0 < b) (s : ℝ) (hs : 0 < b+s) : 0 < scale b s :=
  div_pos (radius_pos _ hs) (radius_pos _ hb)

theorem shift_scale (hb : 0 < b) (s : ℝ) (hs : 0 < b+s) : shift b (scale b s) = s := by
  have h := (radius_pos (-1) hb).ne'
  unfold shift scale
  rw [mul_div_cancel₀ _ h, radius_equation hs]
  ring

theorem shift_mono (hb : 0 < b) : StrictMonoOn (shift b) (Ici 0) := by
  intro x hx y _ hxy
  have h := radius_pos (-1) hb
  have h1 := mul_nonneg h.le (show 0 ≤ x from hx)
  have h2 := mul_lt_mul_of_pos_left hxy h
  have h3 : (radius (-1) b * x)^2 < (radius (-1) b * y)^2 := by nlinarith
  unfold shift
  nlinarith [mul_self_le_mul_self (sq_nonneg _) h3.le]

theorem shift_one (hb : 0 < b) : shift b 1 = 0 := by
  simpa only [scale_zero hb] using shift_scale hb 0 (by simpa)

theorem scale_shift (hb : 0 < b) (t : ℝ) (ht : 0 < t) : scale b (shift b t) = t := by
  have h := radius_pos (-1) hb
  have hp : 0 < b + shift b t := by unfold shift; rw [add_sub_cancel]; positivity
  exact (shift_mono hb).injOn (scale_pos hb _ hp).le ht.le (shift_scale hb _ hp)

theorem scale_strict (hb : 0 < b) {s t : ℝ} (hs : 0 < b+s) (hst : s < t) :
    scale b s < scale b t := by
  have ht : 0 < b+t := by linarith
  apply (shift_mono hb).lt_iff_lt (scale_pos hb _ hs).le (scale_pos hb _ ht).le |>.mp
  rwa [shift_scale hb s hs,shift_scale hb t ht]

structure Band (a : Framing L k q) (b : ℝ) where
  hb : 0 < b
  width : ℝ
  hw : 0 < width
  small : width < b
  R : ℝ
  hR : 1 < R
  room : scale b width < R
  j : Wide k q R → L.X
  full : Full L j
  agree : ∀ p, j (includeWall hR p) = a.a p

theorem band_exists (a : Framing L k q) (hb : 0 < b) (hq : 0 < q) :
    Nonempty (Band a b) := by
  obtain ⟨R,hR,j,hj,e⟩ := Surgery.extend hq a
  have hp : 0 < shift b R := (shift_one hb) ▸
    (shift_mono hb (show (1:ℝ) ∈ Ici 0 by norm_num) (by exact le_trans zero_le_one hR.le) hR)
  obtain ⟨w,hw,hw'⟩ := exists_between (lt_min hb hp)
  obtain ⟨lt,lt'⟩ := lt_min_iff.mp hw'
  have h := scale_strict hb (show 0 < b+w by positivity) lt'
  rw [scale_shift hb R (zero_lt_one.trans hR)] at h
  exact ⟨⟨hb,w,hw,lt,R,hR,h,j,hj,e⟩⟩

def expand (b : ℝ) (z : Plane k q × ℝ) : Plane k q :=
  (z.1.1,scale b z.2 • z.1.2)

def shrink (b : ℝ) (z : Plane k q) : Plane k q × ℝ :=
  ((z.1,‖z.2‖⁻¹ • z.2),shift b ‖z.2‖)

theorem smooth_expand (b : ℝ) : ContDiffOn ℝ ∞ (@expand k q b) {z | 0 < b+z.2} := by
  let U := {z : Plane k q × ℝ | 0 < b + z.2}
  have a : ContDiffOn ℝ ∞ Prod.fst U := contDiffOn_fst
  have h : ContDiffOn ℝ ∞ (fun z => b+z.2) U := contDiffOn_const.add contDiffOn_snd
  have hs := (smooth_radius (contDiffOn_const (c := (-1:ℝ))) h (fun _ hz => hz)).div_const
    (radius (-1) b)
  exact a.fst.prodMk (hs.smul a.snd)

theorem smooth_shrink (b : ℝ) : ContDiffOn ℝ ∞ (@shrink k q b) {z | z.2 ≠ 0} := by
  let U := {z : Plane k q | z.2 ≠ 0}
  have h : ContDiffOn ℝ ∞ Prod.snd U := contDiffOn_snd
  have n := h.norm ℝ (fun _ hz => hz)
  refine (contDiffOn_fst.prodMk ((n.inv fun _ hz => norm_ne_zero_iff.mpr hz).smul h)).prodMk ?_
  unfold shift
  have e := ((contDiffOn_const (c := radius (-1) b)).mul n).pow 2
  exact ((contDiffOn_const.add e).mul e).sub contDiffOn_const

namespace Band
variable {a : Framing L k q} (B : Band a b)

abbrev Strip := Rim k q × Ioo (-B.width) B.width

theorem pos (s : Ioo (-B.width) B.width) : 0 < b + s.val := by
  linarith [B.small,s.property.1]

theorem norm_expand (p : B.Strip) :
    ‖(expand b (dirs p.1,p.2.val)).2‖ = scale b p.2.val := by
  simp [expand,dirs,norm_smul,abs_of_pos (scale_pos B.hb _ (B.pos p.2)),p.1.2.property]

def wide (p : B.Strip) : Wide k q B.R :=
  (p.1.1,⟨(expand b (dirs p.1,p.2.val)).2,by
    rw [B.norm_expand]
    exact ((scale_strict B.hb (B.pos p.2) p.2.property.2).trans B.room).le⟩)

theorem nz (p : B.Strip) : (B.wide p).2.val ≠ 0 :=
  norm_ne_zero_iff.mp (by rw [show ‖(B.wide p).2.val‖ = _ from B.norm_expand p]
                          exact (scale_pos B.hb _ (B.pos p.2)).ne')

theorem inverse (p : B.Strip) :
    shrink b ((B.wide p).1.val,(B.wide p).2.val) = (dirs p.1,p.2.val) := by
  have e : ‖(B.wide p).2.val‖ = scale b p.2.val := B.norm_expand p
  unfold shrink
  dsimp only
  rw [e,shift_scale B.hb _ (B.pos p.2)]
  simp [wide,expand,dirs,smul_smul,(scale_pos B.hb _ (B.pos p.2)).ne']

def signed (p : B.Strip) := B.j (B.wide p)

theorem signed_matches (p : B.Strip) :
    matchesAt (ambient (fun z => (dirs z.1,z.2.val))) (charts L.smooth) B.signed p := by
  intro n s g x _
  rw [show B.signed ∘ g = B.j ∘ (B.wide ∘ g) from rfl,
    ← B.full.2 _ n s (B.wide ∘ g) x rfl]
  constructor
  · intro h
    exact ambient_comp h (isOpen_lt continuous_const (continuous_const.add continuous_snd))
      (B.pos (g x).2) (smooth_expand b)
  · intro h
    have hi := ambient_comp h (isOpen_ne_fun continuous_snd continuous_const)
      (B.nz (g x)) (smooth_shrink b)
    have he : shrink b ∘ (fun z : Wide k q B.R => (z.1.val,z.2.val)) ∘ B.wide =
        fun z => (dirs z.1,z.2.val) := funext B.inverse
    rw [← he]
    exact hi

theorem wide_continuous : Continuous B.wide := by
  have h : Continuous (fun p : B.Strip => expand b (dirs p.1,p.2.val)) :=
    (smooth_expand b).continuousOn.comp_continuous (by unfold dirs; fun_prop) (fun p => B.pos p.2)
  exact (continuous_fst.fst).prodMk (h.snd.subtype_mk _)

theorem wide_embedding : IsEmbedding B.wide := by
  let U := {z : Plane k q | z.2 ≠ 0}
  let g : B.Strip → U := fun p => ⟨((B.wide p).1.val,(B.wide p).2.val),B.nz p⟩
  have hg : Continuous g := ((continuous_subtype_val.comp B.wide_continuous.fst).prodMk
    (continuous_subtype_val.comp B.wide_continuous.snd)).subtype_mk _
  have hi : IsEmbedding g := by
    apply IsEmbedding.of_comp hg (continuousOn_iff_continuous_domRestrict.mp
      (smooth_shrink (k := k) (q := q) b).continuousOn)
    rw [show U.domRestrict (shrink b) ∘ g = (fun p : B.Strip => (dirs p.1,p.2.val)) from
      funext B.inverse]
    exact (IsEmbedding.subtypeVal.prodMap IsEmbedding.subtypeVal).prodMap IsEmbedding.subtypeVal
  exact IsEmbedding.of_comp B.wide_continuous
    (show Continuous (fun z : Wide k q B.R => (z.1.val,z.2.val)) by fun_prop)
    (IsEmbedding.subtypeVal.comp hi)

theorem wide_range :
    range B.wide = {z : Wide k q B.R | ‖z.2.val‖ ∈
      Ioo (scale b (-B.width)) (scale b B.width)} := by
  ext z
  have hl : 0 < b + -B.width := by linarith [B.small]
  constructor
  · rintro ⟨p,rfl⟩
    change ‖(B.wide p).2.val‖ ∈ Ioo (scale b (-B.width)) (scale b B.width)
    rw [show ‖(B.wide p).2.val‖ = _ from B.norm_expand p]
    exact ⟨scale_strict B.hb hl p.2.property.1,scale_strict B.hb (B.pos _) p.2.property.2⟩
  · rintro ⟨h1,h2⟩
    have h0 := (scale_pos B.hb _ hl).trans h1
    have l := shift_mono B.hb (scale_pos B.hb _ hl).le h0.le h1
    have r := shift_mono B.hb h0.le (scale_pos B.hb B.width (by linarith [B.hb,B.hw])).le h2
    rw [shift_scale B.hb _ hl] at l
    rw [shift_scale B.hb _ (by linarith [B.hb,B.hw])] at r
    let v : Sphere q := ⟨‖z.2.val‖⁻¹ • z.2.val,by simp [norm_smul,h0.ne']⟩
    refine ⟨((z.1,v),⟨shift b ‖z.2.val‖,l,r⟩), Prod.ext rfl (Subtype.ext ?_)⟩
    change scale b (shift b ‖z.2.val‖) • (‖z.2.val‖⁻¹ • z.2.val) = z.2.val
    rw [scale_shift B.hb _ h0,smul_smul,mul_inv_cancel₀ h0.ne',one_smul]

theorem signed_open : IsOpenEmbedding B.signed := by
  refine ⟨B.full.1.comp B.wide_embedding,?_⟩
  change IsOpen (range (B.j ∘ B.wide))
  rw [range_comp,B.wide_range]
  let V := {z : Wide k q B.R | ‖z.2.val‖ ∈ Ioo (scale b (-B.width)) (scale b B.width)}
  have hv : IsOpen V := isOpen_Ioo.preimage (continuous_subtype_val.comp continuous_snd).norm
  obtain ⟨W,hW,he⟩ := B.full.1.isInducing.isOpen_iff.mp hv
  have h : B.j '' V = W ∩ B.j '' {p | ‖p.2.val‖ < B.R} := by
    ext x
    constructor
    · rintro ⟨p,hp,rfl⟩
      exact ⟨show p ∈ B.j ⁻¹' W by rw [he];exact hp,⟨p,hp.2.trans B.room,rfl⟩⟩
    · rintro ⟨hx,p,_,rfl⟩
      exact ⟨p,by rw [← he];exact hx,rfl⟩
  exact h.symm ▸ hW.inter (openWide L a.dim B.j B.full.1)

theorem center (p : B.Strip) (h : p.2.val = 0) : B.signed p = a.a (rim p.1) := by
  rw [← B.agree]
  apply congrArg B.j
  exact Prod.ext rfl (Subtype.ext (by simp [wide,expand,h,scale_zero B.hb,dirs,rim,includeWall]))

theorem signed_side (p : B.Strip) : B.signed p ∈ complement a ↔ 0 ≤ p.2.val := by
  have he : ‖(B.wide p).2.val‖ = scale b p.2.val := B.norm_expand p
  have hz : 0 < b + 0 := by simpa using B.hb
  constructor
  · intro h
    by_contra! hn
    have lt := scale_strict B.hb (B.pos p.2) hn
    rw [scale_zero B.hb,← he] at lt
    exact h ⟨((B.wide p).1,⟨_,lt.le⟩),lt,(B.agree _).symm⟩
  · rintro h ⟨u,hu,eq⟩
    rw [← B.agree] at eq
    have e : includeWall B.hR u = B.wide p := B.full.1.injective eq
    have hl : ‖(B.wide p).2.val‖ < 1 := by rw [← e];exact hu
    rw [he] at hl
    rcases h.eq_or_lt with h|h
    · rw [← h,scale_zero B.hb] at hl; exact lt_irrefl _ hl
    · have lt := scale_strict B.hb hz h
      rw [scale_zero B.hb] at lt
      exact lt.asymm hl

abbrev Half := Rim k q × Ico (0 : ℝ) B.width

def extendHalf (p : B.Half) : B.Strip :=
  (p.1,⟨p.2.val,lt_of_lt_of_le (neg_neg_of_pos B.hw) p.2.property.1,p.2.property.2⟩)

def collar (p : B.Half) : complement a :=
  ⟨B.signed (B.extendHalf p),(B.signed_side _).mpr p.2.property.1⟩

theorem collar_range : range B.collar = Subtype.val ⁻¹' range B.signed := by
  ext x
  constructor
  · rintro ⟨p,rfl⟩
    exact ⟨B.extendHalf p,rfl⟩
  · rintro ⟨p,hp⟩
    have hn := (B.signed_side p).mp (hp.symm ▸ x.property)
    exact ⟨(p.1,⟨p.2.val,hn,p.2.property.2⟩),Subtype.ext hp⟩

theorem collar_product : openProduct (ambient (fun p => (dirs p.1,p.2.val)))
    (fun s g x => charts L.smooth s (Subtype.val ∘ g) x) B.collar := by
  refine ⟨⟨?_,?_⟩,?_⟩
  · have he : IsEmbedding B.extendHalf := by
      apply (IsEmbedding.id.prodMap IsEmbedding.subtypeVal).of_comp_iff.mp
      exact IsEmbedding.id.prodMap IsEmbedding.subtypeVal
    exact IsEmbedding.subtypeVal.of_comp_iff.mp (B.signed_open.isEmbedding.comp he)
  · rw [B.collar_range]
    exact B.signed_open.isOpen_range.preimage continuous_subtype_val
  · intro p n s g x _
    exact B.signed_matches _ n s (B.extendHalf ∘ g) x rfl

abbrev Panel := Side k q B.width
def neg : Set B.Panel := {p | p.2.2.val ≤ 0}
def posSet : Set B.Panel := {p | 0 ≤ p.2.2.val}

def raw (p : B.Panel) := (dirs p.1,p.2.1.val,b+p.2.2.val)
theorem raw_coords (p : B.Panel) : coords (recover (B.raw p)) = B.raw p :=
  coords_recover _ _ _ (B.pos p.2.2)

def inner (p : B.neg) : block k q b :=
  ⟨recover (B.raw p.val),by
    have hf : f (recover (B.raw p.val)) = p.val.2.1.val :=
      congrArg (fun z => z.2.1) (B.raw_coords p.val)
    have hr : r (recover (B.raw p.val)) = b + p.val.2.2.val :=
      congrArg (fun z => z.2.2) (B.raw_coords p.val)
    exact ⟨by rw [hf];exact p.val.2.1.property,by rw [hr];exact add_le_of_nonpos_right p.property⟩⟩

theorem inner_open : IsOpenEmbedding B.inner := by
  let U := {z : Plane k q | 0 < r z}
  let g : B.neg → U := fun p => ⟨(B.inner p).val,by
    have he : r (B.inner p).val = b + p.val.2.2.val :=
      congrArg (fun z => z.2.2) (B.raw_coords p.val)
    change 0 < r _
    rw [he]
    exact B.pos _⟩
  have h : Continuous (fun p : B.neg => (B.inner p).val) :=
    (smooth_recover k q).continuousOn.comp_continuous
      (show Continuous (B.raw ∘ (Subtype.val : B.neg → _)) by unfold raw dirs; fun_prop)
      (fun p => B.pos p.val.2.2)
  let undo : Plane k q × ℝ × ℝ → Plane k q × ℝ × ℝ := fun z =>
    (z.1,z.2.1,z.2.2-b)
  have hi : IsEmbedding g := by
    apply IsEmbedding.of_comp (show Continuous g from h.subtype_mk _)
      ((show Continuous undo by unfold undo; fun_prop).comp
        (continuousOn_iff_continuous_domRestrict.mp (smooth_coords k q).continuousOn))
    rw [show (undo ∘ U.domRestrict coords) ∘ g =
        (fun p : B.neg => (dirs p.val.1,p.val.2.1.val,p.val.2.2.val)) by
          funext p
          change undo (coords (recover (B.raw p.val))) = _
          rw [B.raw_coords];simp [undo,raw]]
    exact ((IsEmbedding.subtypeVal.prodMap IsEmbedding.subtypeVal).prodMap
      (IsEmbedding.subtypeVal.prodMap IsEmbedding.subtypeVal)).comp IsEmbedding.subtypeVal
  have hcomp := IsEmbedding.subtypeVal.comp hi
  refine ⟨IsEmbedding.subtypeVal.of_comp_iff.mp hcomp,?_⟩
  have he : range B.inner = {z : block k q b | b-B.width < r z.val} := by
    ext z
    constructor
    · rintro ⟨p,rfl⟩
      have er : r (B.inner p).val = b + p.val.2.2.val :=
        congrArg (fun z => z.2.2) (B.raw_coords p.val)
      change b-B.width < r _
      rw [er]
      linarith [p.val.2.2.property.1]
    · intro hz
      change b-B.width < r z.val at hz
      have hp : 0 < r z.val := by linarith [B.small]
      obtain ⟨hx,hy,hr⟩ := recover_coords z.val hp
      let u : Rim k q := (⟨_,hx⟩,⟨_,hy⟩)
      let t : Time := ⟨f z.val,z.property.1⟩
      let s : Ioo (-B.width) B.width := ⟨r z.val-b,by
        constructor <;> linarith [B.hw,z.property.2]⟩
      refine ⟨⟨(u,t,s),show r z.val-b ≤ 0 by linarith [z.property.2]⟩,Subtype.ext ?_⟩
      change recover ((coords z.val).1,f z.val,b+(r z.val-b)) = z.val
      rw [add_sub_cancel]
      exact hr
  rw [he]
  exact isOpen_lt continuous_const (show Continuous (fun z : block k q b => r z.val) by
    unfold r;fun_prop)

def outerArgs (p : B.posSet) : B.Half × Time :=
  ((p.val.1,⟨p.val.2.2.val,p.property,p.val.2.2.property.2⟩),p.val.2.1)

def outer (p : B.posSet) : Right a := (B.collar (B.outerArgs p).1,(B.outerArgs p).2)

def fromArgs (x : B.Half × Time) : B.posSet :=
  ⟨(x.1.1,x.2,(B.extendHalf x.1).2),x.1.2.property.1⟩

def argsHomeo : B.posSet ≃ₜ B.Half × Time where
  toFun := B.outerArgs
  invFun := B.fromArgs
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by unfold outerArgs;fun_prop
  continuous_invFun := by unfold fromArgs extendHalf;fun_prop

theorem outer_open : IsOpenEmbedding B.outer :=
  (B.collar_product.1.prodMap IsOpenEmbedding.id).comp B.argsHomeo.isOpenEmbedding

def seam (p : B.Panel) : Quadratic.Space a B.hb :=
  if h : p.2.2.val ≤ 0 then inside a B.hb (B.inner ⟨p,h⟩)
  else outside a B.hb (B.outer ⟨p,le_of_not_ge h⟩)

theorem minus (p : B.neg) : B.seam p.val = inside a B.hb (B.inner p) :=
  dite_eq_left p.property

theorem plus (p : B.posSet) : B.seam p.val = outside a B.hb (B.outer p) := by
  unfold seam
  split
  next h =>
    have he := le_antisymm h p.property
    apply (meet _ _ _ _).mpr
    refine ⟨p.val.1,?_,?_⟩
    · change recover (dirs p.val.1,p.val.2.1.val,b+p.val.2.2.val) =
        recover (dirs p.val.1,p.val.2.1.val,b)
      rw [he,add_zero]
    · exact B.center (B.extendHalf (B.outerArgs p).1) he
  next => rfl

theorem continuous_seam : Continuous B.seam := by
  have c : Continuous (fun p : B.Panel => p.2.2.val) := by fun_prop
  have l : ContinuousOn B.seam B.neg := by
    rw [continuousOn_iff_continuous_domRestrict,
      show B.neg.domRestrict B.seam = inside a B.hb ∘ B.inner from funext B.minus]
    exact (insideEmbedding a B.hb).continuous.comp B.inner_open.continuous
  have r : ContinuousOn B.seam B.posSet := by
    rw [continuousOn_iff_continuous_domRestrict,
      show B.posSet.domRestrict B.seam = outside a B.hb ∘ B.outer from funext B.plus]
    exact (outsideEmbedding a B.hb).continuous.comp B.outer_open.continuous
  have h : B.neg ∪ B.posSet = univ := eq_univ_of_forall fun p => le_total p.2.2.val 0
  exact continuousOn_univ.mp (h ▸ l.union_of_isClosed r (isClosed_le c continuous_const)
    (isClosed_le continuous_const c) : ContinuousOn B.seam univ)

def middle (u : Rim k q) (t : Time) : B.Panel :=
  (u,t,⟨0,neg_neg_of_pos B.hw,B.hw⟩)

theorem junction {z : block k q b} {x : Right a} (h : inside a B.hb z = outside a B.hb x) :
    ∃ (p : B.neg) (q : B.posSet), p.val = q.val ∧ B.inner p = z ∧ B.outer q = x := by
  obtain ⟨u,hz,hx⟩ := (meet a B.hb z x).mp h
  let m := B.middle u x.2
  refine ⟨⟨m,le_refl (0:ℝ)⟩,⟨m,le_refl (0:ℝ)⟩,rfl,Subtype.ext ?_,Prod.ext (Subtype.ext ?_) rfl⟩
  · change recover (dirs u,x.2.val,b+0) = z.val
    rw [add_zero,hz]
  · exact (B.center (B.extendHalf (B.outerArgs ⟨m,le_refl (0:ℝ)⟩).1) rfl).trans hx.symm

theorem lift_inner {p : B.Panel} {z : block k q b} (h : B.seam p = inside a B.hb z) :
    ∃ t : B.neg, t.val = p ∧ B.inner t = z := by
  rcases le_total p.2.2.val 0 with hn|hp
  · exact ⟨⟨p,hn⟩,rfl,(insideEmbedding a B.hb).injective ((B.minus ⟨p,hn⟩).symm.trans h)⟩
  obtain ⟨t,u,he,hi,ho⟩ := B.junction (h.symm.trans (B.plus ⟨p,hp⟩))
  exact ⟨t,he.trans (congrArg Subtype.val (B.outer_open.injective ho)),hi⟩

theorem lift_outer {p : B.Panel} {x : Right a} (h : B.seam p = outside a B.hb x) :
    ∃ t : B.posSet, t.val = p ∧ B.outer t = x := by
  rcases le_total 0 p.2.2.val with hp|hn
  · exact ⟨⟨p,hp⟩,rfl,(outsideEmbedding a B.hb).injective ((B.plus ⟨p,hp⟩).symm.trans h)⟩
  obtain ⟨t,u,he,hi,ho⟩ := B.junction ((B.minus ⟨p,hn⟩).symm.trans h)
  exact ⟨u,he.symm.trans (congrArg Subtype.val (B.inner_open.injective hi)),ho⟩

theorem seam_open : IsOpenEmbedding B.seam := by
  refine .of_continuous_injective_isOpenMap B.continuous_seam ?_ ?_
  · intro x y h
    rcases le_total y.2.2.val 0 with hn|hp
    · obtain ⟨u,hx,hu⟩ := B.lift_inner (h.trans (B.minus ⟨y,hn⟩))
      exact hx.symm.trans (congrArg Subtype.val (B.inner_open.injective hu))
    · obtain ⟨u,hx,hu⟩ := B.lift_outer (h.trans (B.plus ⟨y,hp⟩))
      exact hx.symm.trans (congrArg Subtype.val (B.outer_open.injective hu))
  intro U hU
  rw [← (quotient a B.hb).isCoinducing.isOpen_preimage,isOpen_sum_iff]
  change IsOpen (inside a B.hb ⁻¹' (B.seam '' U)) ∧ IsOpen (outside a B.hb ⁻¹' (B.seam '' U))
  have hl : inside a B.hb ⁻¹' (B.seam '' U) = B.inner '' (Subtype.val ⁻¹' U) := by
    ext x
    constructor
    · rintro ⟨p,hp,h⟩
      obtain ⟨u,rfl,he⟩ := B.lift_inner h
      exact ⟨u,hp,he⟩
    · rintro ⟨u,hu,rfl⟩
      exact ⟨_,hu,B.minus u⟩
  have hr : outside a B.hb ⁻¹' (B.seam '' U) = B.outer '' (Subtype.val ⁻¹' U) := by
    ext x
    constructor
    · rintro ⟨p,hp,h⟩
      obtain ⟨u,rfl,he⟩ := B.lift_outer h
      exact ⟨u,hp,he⟩
    · rintro ⟨u,hu,rfl⟩
      exact ⟨_,hu,B.plus u⟩
  rw [hl,hr]
  exact ⟨B.inner_open.isOpenMap _ (hU.preimage continuous_subtype_val),
    B.outer_open.isOpenMap _ (hU.preimage continuous_subtype_val)⟩

theorem seam_height (p : B.Panel) : height a B.hb (B.seam p) = p.2.1.val := by
  rcases le_total p.2.2.val 0 with hn|hp
  · exact (congrArg (height a B.hb) (B.minus ⟨p,hn⟩)).trans
      (congrArg (fun z => z.2.1) (B.raw_coords p))
  · exact congrArg (height a B.hb) (B.plus ⟨p,hp⟩)

end Band

open Filter SmoothManifolds.ModelData
open private localLift from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DGlue
section
universe v
variable {X : Type v} {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {n : ℕ} {s : Set (Euclidean n)} {x : s} {i : X → E}

theorem ambientCongr {g h : s → X} (e : g =ᶠ[𝓝 x] h) :
    ambient i s g x ↔ ambient i s h x := by
  unfold ambient
  simp only [Filter.EventuallyEq.congr_right (e.fun_comp i)]

theorem ambientContinuous [TopologicalSpace X] (hi : IsEmbedding i)
    {g : s → X} (h : ambient i s g x) : ContinuousAt g x := by
  obtain ⟨U,o,hx,G,hG,e⟩ := h
  exact hi.isInducing.continuousAt_iff.mpr
    (((hG.contDiffAt (o.mem_nhds hx)).continuousAt.comp continuousAt_subtype_val).congr e)

theorem ambientPair {j : X → F} (g : s → X) :
    ambient (fun z => (i z,j z)) s g x ↔ ambient i s g x ∧ ambient j s g x := by
  constructor
  · rintro ⟨U,o,hx,G,hG,e⟩
    exact ⟨⟨U,o,hx,Prod.fst ∘ G,hG.fst,e.mono fun y hy => congrArg Prod.fst hy⟩,
      ⟨U,o,hx,Prod.snd ∘ G,hG.snd,e.mono fun y hy => congrArg Prod.snd hy⟩⟩
  · rintro ⟨⟨U,o,hx,G,hG,e⟩,⟨V,v,hy,H,hH,d⟩⟩
    refine ⟨U ∩ V,o.inter v,⟨hx,hy⟩,fun z => (G z,H z),
      (hG.mono inter_subset_left).prodMk (hH.mono inter_subset_right),?_⟩
    filter_upwards [e,d] with y a b
    exact Prod.ext a b

theorem ambientMap {g : s → X} {j : X → F} (h : ambient i s g x)
    {U : Set E} (o : IsOpen U) (hx : i (g x) ∈ U)
    {G : E → F} (hg : ContDiffOn ℝ ∞ G U) (eq : ∀ y, G (i y) = j y) :
    ambient j s g x := by
  rw [show j = G ∘ i from (funext eq).symm]
  exact ambient_comp h o hx hg
end

def cylPlots (a : Framing L k q) : Plots (Right a) :=
  pair (fun s g x => charts L.smooth s (Subtype.val ∘ g) x) (ambient Subtype.val)

namespace Band
variable {a : Framing L k q} (B : Band a b)
  {n : ℕ} {s : Set (Euclidean n)} {x : s}

def panelCoord (p : B.Panel) := (dirs p.1,p.2.1.val,p.2.2.val)

theorem panel_embedding : IsEmbedding B.panelCoord :=
  (IsEmbedding.subtypeVal.prodMap IsEmbedding.subtypeVal).prodMap
    (IsEmbedding.subtypeVal.prodMap IsEmbedding.subtypeVal)

theorem innerPlot (g : s → B.neg) :
    ambient B.panelCoord s (Subtype.val ∘ g) x ↔ ambient Subtype.val s (B.inner ∘ g) x := by
  let j : B.neg → Plane k q × ℝ × ℝ := fun p => B.raw p.val
  let i : B.neg → Plane k q × ℝ × ℝ := fun p => B.panelCoord p.val
  let l : B.neg → Plane k q := fun p => (B.inner p).val
  change ambient i s g x ↔ ambient l s g x
  have h : ambient i s g x ↔ ambient j s g x := by
    constructor
    · intro h
      exact ambientMap h isOpen_univ (mem_univ _) (G := fun z => (z.1,z.2.1,b+z.2.2))
        (by fun_prop) (fun _ => rfl)
    · intro h
      apply ambientMap h isOpen_univ (mem_univ _) (G := fun z => (z.1,z.2.1,z.2.2-b))
        (by fun_prop)
      intro p
      simp [i,j,panelCoord,raw]
  rw [h]
  constructor
  · intro h
    exact ambientMap h (isOpen_lt continuous_const continuous_snd.snd)
      (B.pos (g x).val.2.2) (smooth_recover k q) (fun _ => rfl)
  · intro h
    have he : r (l (g x)) = b + (g x).val.2.2.val :=
      congrArg (fun z => z.2.2) (B.raw_coords (g x).val)
    have hp : 0 < r (l (g x)) := he.symm ▸ B.pos _
    exact ambientMap h (isOpen_lt continuous_const (show Continuous (@r k q) by unfold r;fun_prop))
      hp (smooth_coords k q) (fun p => B.raw_coords p.val)

theorem outerPlot (g : s → B.posSet) :
    ambient B.panelCoord s (Subtype.val ∘ g) x ↔ cylPlots a s (B.outer ∘ g) x := by
  let F := Prod.fst ∘ B.outerArgs ∘ g
  have h : ambient (fun p => (dirs p.1,p.2.val)) s F x ↔
      charts L.smooth s (Subtype.val ∘ B.collar ∘ F) x := B.collar_product.2 _ n s F x rfl
  change ambient B.panelCoord s (Subtype.val ∘ g) x ↔
    charts L.smooth s (Subtype.val ∘ B.collar ∘ F) x ∧
    ambient Subtype.val s (Prod.snd ∘ B.outer ∘ g) x
  rw [← h]
  unfold panelCoord
  rw [ambientPair,ambientPair (i := fun z : B.Panel => z.2.1.val),ambientPair F]
  exact ⟨fun h => ⟨⟨h.1,h.2.2⟩,h.2.1⟩, fun h => ⟨h.1.1,h.2,h.1.2⟩⟩

def plots : Plots (Quadratic.Space a B.hb) := fun s f z =>
  (∃ g : s → B.Panel, ambient B.panelCoord s g z ∧ B.seam ∘ g =ᶠ[𝓝 z] f) ∨
  (f z ∉ range B.seam ∧
    ((∃ g : s → block k q b, ambient Subtype.val s g z ∧ inside a B.hb ∘ g =ᶠ[𝓝 z] f) ∨
     (∃ g : s → Right a, cylPlots a s g z ∧ outside a B.hb ∘ g =ᶠ[𝓝 z] f)))

theorem cyl_continuous {g : s → Right a} (h : cylPlots a s g x) : ContinuousAt g x :=
  (IsEmbedding.subtypeVal.isInducing.continuousAt_iff.mpr h.1.1).prodMk_nhds
    (ambientContinuous IsEmbedding.subtypeVal h.2)

theorem plots_continuous {g : s → Quadratic.Space a B.hb} (h : B.plots s g x) :
    ContinuousAt g x := by
  rcases h with ⟨p,hp,e⟩|⟨_,⟨p,hp,e⟩|⟨p,hp,e⟩⟩
  · exact (B.continuous_seam.continuousAt.comp (ambientContinuous B.panel_embedding hp)).congr e
  · exact ((insideEmbedding a B.hb).continuous.continuousAt.comp
      (ambientContinuous IsEmbedding.subtypeVal hp)).congr e
  · exact ((outsideEmbedding a B.hb).continuous.continuousAt.comp (cyl_continuous hp)).congr e

theorem panel_product : openProduct (ambient B.panelCoord) B.plots B.seam := by
  refine ⟨B.seam_open,?_⟩
  intro p n s g x _
  refine ⟨fun h => Or.inl ⟨g,h,.rfl⟩,?_⟩
  rintro (⟨q,hq,e⟩|⟨h,_⟩)
  · exact (ambientCongr (e.mono fun _ h => B.seam_open.injective h)).mp hq
  · exact (h ⟨_,rfl⟩).elim

theorem cyl_congr {g l : s → Right a} (e : g =ᶠ[𝓝 x] l) :
    cylPlots a s g x ↔ cylPlots a s l x :=
  and_congr (DGlue.chartsCongr L.smooth (e.fun_comp (fun z => z.1.val)))
    (ambientCongr (e.fun_comp Prod.snd))

theorem in_seam {z : block k q b} {p : Right a}
    (h : inside a B.hb z = outside a B.hb p) : inside a B.hb z ∈ range B.seam := by
  obtain ⟨u,_,_,rfl,_⟩ := B.junction h
  exact ⟨_,B.minus u⟩

theorem inner_matches (z : block k q b) :
    matchesAt (ambient Subtype.val) B.plots (inside a B.hb) z := by
  intro n s g x _
  by_cases h : inside a B.hb (g x) ∈ range B.seam
  · obtain ⟨p,hp⟩ := h
    obtain ⟨u,_,hu⟩ := B.lift_inner hp
    have hm : g x ∈ range B.inner := ⟨u,hu⟩
    constructor
    · intro hg
      obtain ⟨t,e⟩ := localLift B.inner_open (ambientContinuous IsEmbedding.subtypeVal hg) hm
      refine Or.inl ⟨Subtype.val ∘ t,(B.innerPlot t).mpr ((ambientCongr e).mpr hg),?_⟩
      exact e.mono fun y hy => (B.minus (t y)).trans (congrArg (inside a B.hb) hy)
    · intro hg
      have hc := (insideEmbedding a B.hb).isInducing.continuousAt_iff.mpr (B.plots_continuous hg)
      obtain ⟨t,e⟩ := localLift B.inner_open hc hm
      rcases hg with ⟨v,hv,ev⟩|⟨hn,_⟩
      · have he : v =ᶠ[𝓝 x] Subtype.val ∘ t := by
          filter_upwards [ev,e] with y hy ey
          exact B.seam_open.injective (hy.trans
            ((B.minus (t y)).trans (congrArg (inside a B.hb) ey)).symm)
        exact (ambientCongr e).mp ((B.innerPlot t).mp ((ambientCongr he).mp hv))
      · exact (hn ⟨p,hp⟩).elim
  · refine ⟨fun hg => Or.inr ⟨h,Or.inl ⟨g,hg,.rfl⟩⟩,?_⟩
    rintro (⟨p,_,e⟩|⟨_,⟨p,hp,e⟩|⟨p,_,e⟩⟩)
    · exact (h ⟨_,e.eq_of_nhds⟩).elim
    · exact (ambientCongr (e.mono fun _ he => (insideEmbedding a B.hb).injective he)).mp hp
    · exact (h (B.in_seam (z := g x) (p := p x) e.eq_of_nhds.symm)).elim

theorem liftPlot {X : Type} {Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    {i : X → Y} (hi : IsOpenEmbedding i) {f : s → Y} (hf : ContinuousAt f x)
    (hm : f x ∈ range i) : ∃ g : s → X, i ∘ g =ᶠ[𝓝 x] f := by
  classical
  let g (z : s) := if h : f z ∈ range i then h.choose else hm.choose
  refine ⟨g,?_⟩
  filter_upwards [hf.eventually (hi.isOpen_range.eventually_mem hm)] with z hz
  change i (g z) = f z
  unfold g
  rw [dite_eq_left hz]
  exact hz.choose_spec

theorem outer_matches (z : Right a) :
    matchesAt (cylPlots a) B.plots (outside a B.hb) z := by
  intro n s g x _
  by_cases h : outside a B.hb (g x) ∈ range B.seam
  · obtain ⟨p,hp⟩ := h
    obtain ⟨u,_,hu⟩ := B.lift_outer hp
    have hm : g x ∈ range B.outer := ⟨u,hu⟩
    constructor
    · intro hg
      obtain ⟨t,e⟩ := liftPlot B.outer_open (cyl_continuous hg) hm
      refine Or.inl ⟨Subtype.val ∘ t,(B.outerPlot t).mpr ((cyl_congr e).mpr hg),?_⟩
      exact e.mono fun y hy => (B.plus (t y)).trans (congrArg (outside a B.hb) hy)
    · intro hg
      have hc := (outsideEmbedding a B.hb).isInducing.continuousAt_iff.mpr (B.plots_continuous hg)
      obtain ⟨t,e⟩ := liftPlot B.outer_open hc hm
      rcases hg with ⟨v,hv,ev⟩|⟨hn,_⟩
      · have he : v =ᶠ[𝓝 x] Subtype.val ∘ t := by
          filter_upwards [ev,e] with y hy ey
          exact B.seam_open.injective (hy.trans
            ((B.plus (t y)).trans (congrArg (outside a B.hb) ey)).symm)
        exact (cyl_congr e).mp ((B.outerPlot t).mp ((ambientCongr he).mp hv))
      · exact (hn ⟨p,hp⟩).elim
  · refine ⟨fun hg => Or.inr ⟨h,Or.inr ⟨g,hg,.rfl⟩⟩,?_⟩
    rintro (⟨p,_,e⟩|⟨_,⟨p,_,e⟩|⟨p,hp,e⟩⟩)
    · exact (h ⟨_,e.eq_of_nhds⟩).elim
    · have he : inside a B.hb (p x) = outside a B.hb (g x) := e.eq_of_nhds
      exact (h (he ▸ B.in_seam he)).elim
    · exact (cyl_congr (e.mono fun _ he => (outsideEmbedding a B.hb).injective he)).mp hp


def upperPlots : Plots (Upper a B.hb) := fun s g x => B.plots s (Subtype.val ∘ g) x

def atTop (p : B.Strip) : B.Panel := (p.1,finish,p.2)

def upperSeam (p : B.Strip) : Upper a B.hb := ⟨B.seam (B.atTop p),B.seam_height _⟩

theorem upper_open : IsOpenEmbedding B.upperSeam := by
  have he : IsEmbedding B.atTop := by
    refine IsEmbedding.of_comp (show Continuous B.atTop by unfold atTop; fun_prop)
      (show Continuous (fun z : B.Panel => (z.1,z.2.2)) by fun_prop) ?_
    exact IsEmbedding.id
  refine ⟨IsEmbedding.subtypeVal.of_comp_iff.mp (B.seam_open.isEmbedding.comp he),?_⟩
  have hr : range B.upperSeam = Subtype.val ⁻¹' range B.seam := by
    ext x
    constructor
    · rintro ⟨p,rfl⟩
      exact ⟨_,rfl⟩
    · rintro ⟨p,hp⟩
      have ht : finish = p.2.1 := Subtype.ext
        ((B.seam_height p).symm.trans ((congrArg (height a B.hb) hp).trans x.property)).symm
      have e : B.atTop (p.1,p.2.2) = p := Prod.ext rfl (Prod.ext ht rfl)
      exact ⟨_,Subtype.ext ((congrArg B.seam e).trans hp)⟩
  rw [hr]
  exact B.seam_open.isOpen_range.preimage continuous_subtype_val

theorem upper_product :
    openProduct (ambient (fun p => (p.1.1.val,p.1.2.val,p.2.val))) B.upperPlots B.upperSeam := by
  refine ⟨B.upper_open,?_⟩
  intro p n s g x _
  refine Iff.trans ?_ (B.panel_product.2 _ n s (B.atTop ∘ g) x rfl)
  constructor
  · intro h
    exact ambientMap (j := B.panelCoord ∘ B.atTop) h isOpen_univ (mem_univ _)
      (G := fun z => ((z.1,z.2.1),(1:ℝ),z.2.2)) (by fun_prop) (fun _ => rfl)
  · intro h
    change ambient (B.panelCoord ∘ B.atTop) s g x at h
    exact ambientMap h isOpen_univ (mem_univ _)
      (G := fun z => (z.1.1,z.1.2,z.2.2)) (by fun_prop) (fun _ => rfl)

theorem upper_center (p : B.Strip) (h : p.2.val = 0) :
    B.upperSeam p = insertWall a B.hb (rim p.1.swap) := by
  apply Subtype.ext
  refine (B.minus ⟨B.atTop p,h.le⟩).trans (congrArg (inside a B.hb) (Subtype.ext ?_))
  change recover (dirs p.1,finish.val,b+p.2.val) = (bottom b (rim p.1.swap)).swap
  rw [h,add_zero,rim_bottom B.hb]
  simp [recover,dirs,finish]

theorem upper_sides (p : B.Strip) :
    (B.upperSeam p ∈ range (keep a B.hb) ↔ 0 ≤ p.2.val) ∧
    (B.upperSeam p ∈ range (insertWall a B.hb) ↔ p.2.val ≤ 0) := by
  constructor
  · constructor
    · rintro ⟨x,hx⟩
      obtain ⟨u,he,_⟩ := B.lift_outer (p := B.atTop p) (x := (x,finish))
        (congrArg Subtype.val hx.symm)
      exact (show B.atTop p ∈ B.posSet from he ▸ u.property)
    · intro h
      exact ⟨_,Subtype.ext (B.plus ⟨B.atTop p,h⟩).symm⟩
  · constructor
    · rintro ⟨x,hx⟩
      obtain ⟨u,he,_⟩ := B.lift_inner (p := B.atTop p) (z := high B.hb x)
        (congrArg Subtype.val hx.symm)
      exact (show B.atTop p ∈ B.neg from he ▸ u.property)
    · intro h
      let z := B.inner ⟨B.atTop p,h⟩
      have he : B.seam (B.atTop p) = inside a B.hb z := B.minus ⟨B.atTop p,h⟩
      have ht : f z.val = 1 := (congrArg (height a B.hb) he).symm.trans (B.seam_height _)
      obtain ⟨w,hw⟩ := show z.val ∈ range (fun w : Wall q k => (bottom b w).swap) by
        rw [top_range B.hb]; exact ⟨z.property,ht⟩
      exact ⟨w,Subtype.ext ((congrArg (inside a B.hb) (Subtype.ext hw)).trans he.symm)⟩

theorem keep_matches (y : complement a) :
    matchesAt (fun s g x => charts L.smooth s (Subtype.val ∘ g) x)
      B.upperPlots (keep a B.hb) y := by
  intro n s g x _
  refine Iff.trans ?_ (B.outer_matches _ n s (fun z => (g z,finish)) x rfl)
  exact ⟨fun h => ⟨h,univ,isOpen_univ,mem_univ _,fun _ => 1,contDiffOn_const,.rfl⟩,fun h => h.1⟩

theorem insert_matches (y : Wall q k) :
    matchesAt (wallPlots q k) B.upperPlots (insertWall a B.hb) y := by
  intro n s g x _
  refine Iff.trans ?_ (B.inner_matches _ n s (high B.hb ∘ g) x rfl)
  change ambient (fun z => (z.1.val,z.2.val)) s g x ↔
    ambient (fun z => (bottom b z).swap) s g x
  constructor
  · intro h
    exact ambientMap h isOpen_univ (mem_univ _)
      (G := Prod.swap ∘ foot b)
      ((contDiff_snd.prodMk contDiff_fst).comp (foot_smooth b)).contDiffOn (fun _ => rfl)
  · intro h
    exact ambientMap h isOpen_univ (mem_univ _)
      (G := unfoot b ∘ Prod.swap)
      ((unfoot_smooth b).comp (contDiff_snd.prodMk contDiff_fst)).contDiffOn
      (fun z => unfoot_foot B.hb (z.1.val,z.2.val))

def atBottom (p : B.Strip) : B.Panel := (p.1,start,p.2)

theorem lower_signed (p : B.Strip) :
    incoming a B.hb (B.signed p) = B.seam (B.atBottom p) := by
  rcases le_total 0 p.2.val with hp|hn
  · exact (incoming_cut a B.hb (.inr ⟨B.signed p,(B.signed_side p).mpr hp⟩)).trans
      (B.plus ⟨B.atBottom p,hp⟩).symm
  have hle : scale b p.2.val ≤ 1 := by
    rcases hn.eq_or_lt with h|h
    · rw [h,scale_zero B.hb]
    · exact (scale_strict B.hb (B.pos _) h).le.trans_eq (scale_zero B.hb)
  let y : Disk q := ⟨scale b p.2.val • p.1.2.val,by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (scale_pos B.hb _ (B.pos _)),p.1.2.property,mul_one]
    exact hle⟩
  let z : Wall k q := (p.1.1,y)
  have e : B.signed p = a.a z := B.agree z
  rw [e]
  refine (incoming_cut a B.hb (.inl z)).trans (Eq.trans ?_ (B.minus ⟨B.atBottom p,hn⟩).symm)
  apply congrArg (inside a B.hb)
  apply Subtype.ext
  change bottom b z = recover (dirs p.1,(-1:ℝ),b+p.2.val)
  rw [← rim_bottom (B.pos p.2)]
  have ey : radius (-1) b • y.val = radius (-1) (b+p.2.val) • p.1.2.val := by
    simp only [y,scale,smul_smul,mul_div_cancel₀ _ (radius_pos (-1) B.hb).ne']
  simp [bottom,z,ey,rim]

theorem plots_congr {g h : s → Quadratic.Space a B.hb} (e : g =ᶠ[𝓝 x] h) :
    B.plots s g x ↔ B.plots s h x := by
  unfold plots
  simp only [e.eq_of_nhds,Filter.EventuallyEq.congr_right e]

theorem lift_mem {X : Type*} {i : X → L.X} {g : s → L.X}
    (h : ∀ᶠ y in 𝓝 x, g y ∈ range i) : ∃ p : s → X, i ∘ p =ᶠ[𝓝 x] g := by
  classical
  let p (z : s) := if hz : g z ∈ range i then hz.choose else h.self_of_nhds.choose
  refine ⟨p,?_⟩
  filter_upwards [h] with y hy
  change i (p y) = g y
  unfold p
  rw [dite_eq_left hy]
  exact hy.choose_spec

theorem incoming_strip (g : s → B.Strip) :
    charts L.smooth s (B.signed ∘ g) x ↔ B.plots s (incoming a B.hb ∘ B.signed ∘ g) x := by
  rw [show incoming a B.hb ∘ B.signed ∘ g = B.seam ∘ B.atBottom ∘ g from
    funext fun y => B.lower_signed (g y)]
  refine (B.signed_matches _ n s g x rfl).symm.trans
    (Iff.trans ?_ (B.panel_product.2 _ n s (B.atBottom ∘ g) x rfl))
  constructor
  · intro h
    exact ambientMap (j := B.panelCoord ∘ B.atBottom) h isOpen_univ (mem_univ _)
      (G := fun z => (z.1,(-1:ℝ),z.2)) (by fun_prop) (fun _ => rfl)
  · intro h
    change ambient (B.panelCoord ∘ B.atBottom) s g x at h
    exact ambientMap h isOpen_univ (mem_univ _)
      (G := fun z => (z.1,z.2.2)) (by fun_prop) (fun _ => rfl)

theorem incoming_wall (g : s → Wall k q) :
    charts L.smooth s (a.a ∘ g) x ↔ B.plots s (incoming a B.hb ∘ a.a ∘ g) x := by
  rw [show incoming a B.hb ∘ a.a ∘ g = inside a B.hb ∘ low B.hb ∘ g from
    funext fun y => incoming_cut a B.hb (.inl (g y))]
  refine (a.smooth _ n s g x rfl).symm.trans
    (Iff.trans ?_ (B.inner_matches _ n s (low B.hb ∘ g) x rfl))
  change ambient (fun z => (z.1.val,z.2.val)) s g x ↔ ambient (bottom b) s g x
  constructor
  · intro h
    exact ambientMap h isOpen_univ (mem_univ _) (foot_smooth b).contDiffOn (fun _ => rfl)
  · intro h
    exact ambientMap h isOpen_univ (mem_univ _) (unfoot_smooth b).contDiffOn
      (fun z => unfoot_foot B.hb (z.1.val,z.2.val))

theorem incoming_kept (g : s → complement a) :
    charts L.smooth s (Subtype.val ∘ g) x ↔
      B.plots s (incoming a B.hb ∘ Subtype.val ∘ g) x := by
  rw [show incoming a B.hb ∘ Subtype.val ∘ g = outside a B.hb ∘ (fun z => (g z,start)) from
    funext fun y => incoming_cut a B.hb (.inr (g y))]
  refine Iff.trans ?_ (B.outer_matches _ n s (fun z => (g z,start)) x rfl)
  exact ⟨fun h => ⟨h,univ,isOpen_univ,mem_univ _,fun _ => -1,contDiffOn_const,.rfl⟩,fun h => h.1⟩

theorem incoming_local (g : s → L.X) (h : ContinuousAt g x) :
    charts L.smooth s g x ↔ B.plots s (incoming a B.hb ∘ g) x := by
  by_cases hs : g x ∈ range B.signed
  · obtain ⟨p,e⟩ := liftPlot B.signed_open h hs
    exact (DGlue.chartsCongr L.smooth e).symm.trans
      ((B.incoming_strip p).trans (B.plots_congr (e.fun_comp _)))
  by_cases hg : g x ∈ range a.a
  · obtain ⟨w,hw⟩ := hg
    have hl : ‖w.2.val‖ < 1 := by
      by_contra! hn
      let u : Rim k q := (w.1,⟨_,w.2.property.antisymm hn⟩)
      let p : B.Strip := (u,⟨0,neg_neg_of_pos B.hw,B.hw⟩)
      exact hs ⟨p,(B.center p rfl).trans hw⟩
    have he : ∀ᶠ y in 𝓝 x, g y ∈ range a.a := by
      filter_upwards [h.eventually ((openImage a).eventually_mem ⟨w,hl,hw⟩)] with y hy
      exact image_subset_range _ _ hy
    obtain ⟨p,e⟩ := lift_mem he
    exact (DGlue.chartsCongr L.smooth e).symm.trans
      ((B.incoming_wall p).trans (B.plots_congr (e.fun_comp _)))
  have := L.smooth.topologicalManifold.hausdorff
  have := sphereCompact k
  have := diskCompact q
  have ho := (isCompact_range a.emb.continuous).isClosed.isOpen_compl
  have he : ∀ᶠ y in 𝓝 x, g y ∈ range (Subtype.val : complement a → L.X) := by
    filter_upwards [h.eventually (ho.eventually_mem hg)] with y hy
    exact ⟨⟨g y,fun hh => hy (image_subset_range _ _ hh)⟩,rfl⟩
  obtain ⟨p,e⟩ := lift_mem he
  exact (DGlue.chartsCongr L.smooth e).symm.trans
    ((B.incoming_kept p).trans (B.plots_congr (e.fun_comp _)))

theorem incoming_matches (y : L.X) :
    matchesAt (charts L.smooth) B.plots (incoming a B.hb) y := by
  intro n s g x _
  constructor
  · intro h
    exact (B.incoming_local g h.1).mp h
  · intro h
    exact (B.incoming_local g ((incomingEmbedding a B.hb).isInducing.continuousAt_iff.mpr
      (B.plots_continuous h))).mpr h

open TopologicalSpace

include B in
theorem countable : SecondCountableTopology (Quadratic.Space a B.hb) := by
  have := L.smooth.topologicalManifold.secondCountable
  have := hausdorff a B.hb
  have := isCompact_iff_compactSpace.mp (compactBlock k q b)
  let U := (range (outside a B.hb))ᶜ
  let V := (range (inside a B.hb))ᶜ
  have hu : IsOpen U := (isCompact_range (outsideEmbedding a B.hb).continuous).isClosed.isOpen_compl
  have hv : IsOpen V := (isCompact_range (insideEmbedding a B.hb).continuous).isClosed.isOpen_compl
  have h : ∀ y : Quadratic.Space a B.hb, y ∈ range (inside a B.hb) ∨ y ∈ range (outside a B.hb) := by
    intro y
    obtain ⟨x,rfl⟩ := (quotient a B.hb).surjective y
    cases x
    · exact .inl ⟨_,rfl⟩
    · exact .inr ⟨_,rfl⟩
  have cu : SecondCountableTopology U := by
    have hh : U ⊆ range (inside a B.hb) := fun y hy => (h y).resolve_right hy
    have := (insideEmbedding a B.hb).toHomeomorph.symm.isEmbedding.secondCountableTopology
    exact (IsEmbedding.of_comp (continuous_inclusion hh) continuous_subtype_val
      IsEmbedding.subtypeVal).secondCountableTopology
  have cv : SecondCountableTopology V := by
    have hh : V ⊆ range (outside a B.hb) := fun y hy => (h y).resolve_left hy
    have := (outsideEmbedding a B.hb).toHomeomorph.symm.isEmbedding.secondCountableTopology
    exact (IsEmbedding.of_comp (continuous_inclusion hh) continuous_subtype_val
      IsEmbedding.subtypeVal).secondCountableTopology
  let j : (U ⊕ V) ⊕ B.Panel → Quadratic.Space a B.hb :=
    Sum.elim (Sum.elim Subtype.val Subtype.val) B.seam
  have sur : Function.Surjective j := by
    intro y
    by_cases hy : y ∈ U
    · exact ⟨.inl (.inl ⟨y,hy⟩),rfl⟩
    by_cases hx : y ∈ V
    · exact ⟨.inl (.inr ⟨y,hx⟩),rfl⟩
    obtain ⟨p,hp⟩ := not_not.mp hy
    obtain ⟨z,rfl⟩ := not_not.mp hx
    obtain ⟨t,ht⟩ := B.in_seam hp.symm
    exact ⟨.inr t,ht⟩
  exact (IsOpenQuotientMap.mk sur
    ((continuous_subtype_val.sumElim continuous_subtype_val).sumElim B.continuous_seam)
    ((hu.isOpenMap_subtype_val.sumElim hv.isOpenMap_subtype_val).sumElim
      B.seam_open.isOpenMap)).secondCountableTopology

end Band

/-- Move to negative height t along the trajectories of (-x,y).
All divisions are by positive numbers on the indicated open domain. -/
def slide (z : Plane k q) (t : ℝ) : Plane k q :=
  let l := radius (-t) (r z)
  ((l / ‖z.1‖) • z.1,(‖z.1‖ / l) • z.2)

theorem r_nonneg (z : Plane k q) : 0 ≤ r z := by unfold r; positivity

theorem big_pos {s t : ℝ} (hs : 0 ≤ s) (ht : 0 < t) : 0 < radius t s := by
  unfold radius
  positivity

theorem big_sq {s t : ℝ} (hs : 0 ≤ s) (ht : 0 < t) :
    radius t s ^ 2 = (Real.sqrt (t^2 + 4*s) + t)/2 :=
  Real.sq_sqrt (by positivity)

theorem big_eq {s t : ℝ} (hs : 0 ≤ s) (ht : 0 < t) :
    radius t s ^ 2 * (radius t s ^ 2 - t) = s := by
  rw [big_sq hs ht]
  linear_combination Real.sq_sqrt (show 0 ≤ t^2 + 4*s by positivity) / 4

theorem slide_norm {z : Plane k q} (hx : z.1 ≠ 0) {t : ℝ} (ht : t < 0) :
    ‖(slide z t).1‖ = radius (-t) (r z) := by
  have hl := big_pos (r_nonneg z) (neg_pos.mpr ht)
  have hp := norm_pos_iff.mpr hx
  simp [slide,norm_smul,abs_of_pos hl,div_mul_cancel₀ _ hp.ne']

theorem slide_r {z : Plane k q} (hx : z.1 ≠ 0) {t : ℝ} (ht : t < 0) :
    r (slide z t) = r z := by
  have hl := big_pos (r_nonneg z) (neg_pos.mpr ht)
  rw [r,slide_norm hx ht]
  change radius (-t) (r z) ^ 2 * ‖(‖z.1‖ / radius (-t) (r z)) • z.2‖ ^ 2 = _
  rw [norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,div_pow,← mul_assoc,
    mul_div_cancel₀ _ (pow_ne_zero 2 hl.ne')]
  rfl

theorem slide_f {z : Plane k q} (hx : z.1 ≠ 0) {t : ℝ} (ht : t < 0) :
    f (slide z t) = t := by
  have h := slide_r hx ht
  have hl := big_pos (r_nonneg z) (neg_pos.mpr ht)
  have he := big_eq (r_nonneg z) (neg_pos.mpr ht)
  rw [r,slide_norm hx ht] at h
  rw [f,slide_norm hx ht]
  have h' := mul_left_cancel₀ (pow_ne_zero 2 hl.ne') (h.trans he.symm)
  linarith

theorem slide_slide {z : Plane k q} (hx : z.1 ≠ 0) {t : ℝ} (ht : t < 0) (s : ℝ) :
    slide (slide z t) s = slide z s := by
  have hl := big_pos (r_nonneg z) (neg_pos.mpr ht)
  have hp := norm_pos_iff.mpr hx
  rw [slide,slide_norm hx ht,slide_r hx ht]
  simp only [slide,smul_smul]
  congr 2 <;> field_simp

theorem slide_self {z : Plane k q} (hx : z.1 ≠ 0) : slide z (f z) = z := by
  have h : radius (-f z) (r z) = ‖z.1‖ := by
    unfold radius
    rw [neg_sq,discriminant,show (‖z.1‖^2 + ‖z.2‖^2 + -f z)/2 = ‖z.1‖^2 by unfold f;ring,
      Real.sqrt_sq (norm_nonneg _)]
  simp [slide,h,div_self (norm_ne_zero_iff.mpr hx)]

theorem slide_side (u : Rim k q) (hb : 0 < b) (t : ℝ) {s : ℝ} (_hs : s < 0) :
    slide (recover (dirs u,t,b)) s = recover (dirs u,s,b) := by
  have hx := radius_pos (-t) hb
  have hy := radius_pos t hb
  have hl := radius_pos (-s) hb
  have e := congrArg (fun z => z.2.2) (coords_recover u t b hb)
  change r (recover (dirs u,t,b)) = b at e
  have H (t : ℝ) : radius (-t) b * radius t b = Real.sqrt b := by
    have he := congrArg (fun z => z.2.2) (coords_recover u t b hb)
    change r (recover (dirs u,t,b)) = b at he
    simp only [r,recover,dirs,norm_smul,Real.norm_eq_abs,u.1.property,u.2.property,
      mul_one,sq_abs,← mul_pow] at he
    exact (Real.sqrt_sq (mul_nonneg (radius_pos _ hb).le (radius_pos _ hb).le)).symm.trans
      (congrArg Real.sqrt he)
  rw [slide,e]
  simp only [recover,dirs,norm_smul,Real.norm_eq_abs,abs_of_pos hx,u.1.property,mul_one,
    smul_smul,div_mul_cancel₀ _ hx.ne']
  rw [div_mul_eq_mul_div,H t,← H s,mul_div_cancel_left₀ _ hl.ne']

def slideDomain (k q : ℕ) : Set (Plane k q × ℝ) := {z | z.1.1 ≠ 0 ∧ z.2 < 0}

theorem slide_open : IsOpen (slideDomain k q) :=
  (isOpen_ne_fun continuous_fst.fst continuous_const).inter
    (isOpen_lt continuous_snd continuous_const)

theorem slide_smooth :
    ContDiffOn ℝ ∞ (fun z : Plane k q × ℝ => slide z.1 z.2) (slideDomain k q) := by
  let U := slideDomain k q
  have a : ContDiffOn ℝ ∞ Prod.fst U := contDiffOn_fst
  have h : ContDiffOn ℝ ∞ (fun z => -z.2) U := contDiffOn_snd.neg
  have d : ContDiffOn ℝ ∞ (fun z => r z.1) U :=
    (a.fst.norm_sq ℝ).mul (a.snd.norm_sq ℝ)
  have n := a.fst.norm ℝ (fun _ hz => hz.1)
  have hl : ContDiffOn ℝ ∞ (fun z => radius (-z.2) (r z.1)) U := by
    have g := ((h.pow 2).add ((contDiffOn_const (c := (4:ℝ))).mul d)).sqrt
      (fun z hz => by have := neg_pos.mpr hz.2;have := r_nonneg z.1;positivity)
    exact ((g.add h).div_const 2).sqrt (fun z hz => by have := neg_pos.mpr hz.2;positivity)
  exact ((hl.div n fun _ hz => norm_ne_zero_iff.mpr hz.1).smul a.fst).prodMk
    ((n.div hl fun z hz => (big_pos (r_nonneg z.1) (neg_pos.mpr hz.2)).ne').smul a.snd)

def regular (up : Bool) (t : ℝ) : Prop := if up then 0 < t else t < 0

def move (up : Bool) (z : Plane k q) (t : ℝ) :=
  if up then (slide z.swap (-t)).swap else slide z t

theorem neg_ne {z : Plane k q} (hz : f z < 0) : z.1 ≠ 0 := by
  intro he
  simp only [f,he,norm_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,sub_zero] at hz
  exact (sq_nonneg _).not_gt hz

theorem f_swap (z : Plane k q) : f z.swap = -f z := by simp [f]
theorem r_swap (z : Plane k q) : r z.swap = r z := mul_comm _ _

theorem swap_neg {z : Plane k q} (h : 0 < f z) : f z.swap < 0 := by
  rw [f_swap];exact neg_neg_of_pos h

variable {up : Bool}

theorem move_eq {z : Plane k q} {t : ℝ} (hz : regular up (f z)) (ht : regular up t) :
    f (move up z t) = t ∧ r (move up z t) = r z := by
  cases up
  · exact ⟨slide_f (neg_ne hz) ht,slide_r (neg_ne hz) ht⟩
  · have hx := neg_ne (swap_neg (z := z) hz)
    change f (slide z.swap (-t)).swap = t ∧ r (slide z.swap (-t)).swap = r z
    rw [f_swap,r_swap,slide_f hx (neg_neg_of_pos ht),slide_r hx (neg_neg_of_pos ht),r_swap,neg_neg]
    exact ⟨rfl,rfl⟩

theorem move_move {z : Plane k q} {t : ℝ} (hz : regular up (f z)) (ht : regular up t)
    (s : ℝ) : move up (move up z t) s = move up z s := by
  cases up
  · exact slide_slide (neg_ne hz) ht s
  · exact congrArg Prod.swap (slide_slide (neg_ne (swap_neg (z := z) hz))
      (neg_neg_of_pos ht) (-s))

theorem move_self {z : Plane k q} (hz : regular up (f z)) : move up z (f z) = z := by
  cases up
  · exact slide_self (neg_ne hz)
  · change (slide z.swap (-f z)).swap = z
    rw [← f_swap,slide_self (neg_ne (swap_neg hz)),Prod.swap_swap]

theorem move_side (u : Rim k q) (hb : 0 < b) (t : ℝ) {s : ℝ} (hs : regular up s) :
    move up (recover (dirs u,t,b)) s = recover (dirs u,s,b) := by
  cases up
  · exact slide_side _ hb _ hs
  · have e (t : ℝ) : (recover (dirs u,t,b)).swap = recover (dirs u.swap,-t,b) := by
      simp [recover,dirs]
    apply Prod.swap_injective
    change slide (recover (dirs u,t,b)).swap (-s) = _
    rw [e,e,slide_side _ hb _ (neg_neg_of_pos hs)]

def moveDomain (up : Bool) (k q : ℕ) : Set (Plane k q × ℝ) :=
  {z | regular up (f z.1) ∧ regular up z.2}

theorem regular_open (up : Bool) : IsOpen {s | regular up s} := by
  cases up
  · exact isOpen_Iio
  · exact isOpen_Ioi

theorem move_open : IsOpen (moveDomain up k q) := by
  have c : Continuous (@f k q) := by unfold f;fun_prop
  exact ((regular_open up).preimage (c.comp continuous_fst)).inter
    ((regular_open up).preimage continuous_snd)

theorem move_smooth : ContDiffOn ℝ ∞ (fun z : Plane k q × ℝ => move up z.1 z.2)
    (moveDomain up k q) := by
  cases up
  · exact slide_smooth.mono (fun _ h => ⟨neg_ne h.1,h.2⟩)
  · let j : Plane k q × ℝ → Plane q k × ℝ := fun p => (p.1.swap,-p.2)
    have hj : ContDiff ℝ ∞ j := by unfold j Prod.swap;fun_prop
    have hm : MapsTo j (moveDomain true k q) (slideDomain q k) :=
      fun _ h => ⟨neg_ne (swap_neg h.1),neg_neg_of_pos h.2⟩
    have h := slide_smooth.comp hj.contDiffOn hm
    exact h.snd.prodMk h.fst

variable {a : Framing L k q} {hb : 0 < b}

def translateBlock (z : block k q b) (t : Time)
    (hz : regular up (f z.val)) (ht : regular up t.val) : block k q b :=
  ⟨move up z.val t.val,by
    obtain ⟨he,hr⟩ := move_eq hz ht
    exact ⟨by rw [he];exact t.property,by rw [hr];exact z.property.2⟩⟩

def transport (up : Bool) (p : Quadratic.Space a hb) (t : Time) : Quadratic.Space a hb := by
  classical
  exact if h : p ∈ range (outside a hb) then outside a hb (h.choose.1,t)
    else if e : ∃ z, inside a hb z = p ∧ regular up (f z.val) ∧ regular up t.val then
      inside a hb (translateBlock e.choose t e.choose_spec.2.1 e.choose_spec.2.2)
    else p

theorem transport_outside (up : Bool) (p : Right a) (t : Time) :
    transport up (outside a hb p) t = outside a hb (p.1,t) := by
  unfold transport
  rw [dite_eq_left (mem_range_self p)]
  have he := (outsideEmbedding a hb).injective
    (show outside a hb _ = outside a hb p from (mem_range_self (f := outside a hb) p).choose_spec)
  rw [he]

theorem transport_inside (z : block k q b) (t : Time)
    (hz : regular up (f z.val)) (ht : regular up t.val) :
    transport up (inside a hb z) t = inside a hb (translateBlock z t hz ht) := by
  unfold transport
  split
  next h =>
    obtain ⟨u,he,hu⟩ := (meet a hb z h.choose).mp h.choose_spec.symm
    apply ((meet a hb _ _).mpr _).symm
    exact ⟨u,by change move up z.val t.val = _; rw [he,move_side u hb _ ht],hu⟩
  next =>
    split
    next e =>
      have h := (insideEmbedding a hb).injective e.choose_spec.1
      exact congrArg (inside a hb) (Subtype.ext (congrArg (fun y : block k q b =>
        move up y.val t.val) h))
    next e => exact (e ⟨z,rfl,hz,ht⟩).elim

theorem cover_pieces (p : Quadratic.Space a hb) :
    (∃ z, inside a hb z = p) ∨ (∃ y, outside a hb y = p) := by
  obtain ⟨x,rfl⟩ := (quotient a hb).surjective p
  cases x
  · exact Or.inl ⟨_,rfl⟩
  · exact Or.inr ⟨_,rfl⟩

theorem transport_height {p : Quadratic.Space a hb} {t : Time}
    (hp : regular up (height a hb p)) (ht : regular up t.val) :
    height a hb (transport up p t) = t.val := by
  rcases cover_pieces p with ⟨z,rfl⟩|⟨y,rfl⟩
  · rw [onBlock] at hp
    rw [transport_inside z t hp ht]
    exact (move_eq hp ht).1
  · rw [transport_outside,onCylinder]

theorem transport_trans {p : Quadratic.Space a hb} {t s : Time}
    (hp : regular up (height a hb p)) (ht : regular up t.val) (hs : regular up s.val) :
    transport up (transport up p t) s = transport up p s := by
  rcases cover_pieces p with ⟨z,rfl⟩|⟨y,rfl⟩
  · rw [onBlock] at hp
    have hh : regular up (f (translateBlock z t hp ht).val) := by
      change regular up (f (move up z.val t.val))
      rw [(move_eq hp ht).1]
      exact ht
    rw [transport_inside z t hp ht,transport_inside _ _ hh hs,transport_inside _ _ hp hs]
    exact congrArg (inside a hb) (Subtype.ext (move_move hp ht s.val))
  · simp only [transport_outside]

theorem transport_self {p : Quadratic.Space a hb} {t : Time}
    (hp : regular up (height a hb p)) (ht : height a hb p = t.val) :
    transport up p t = p := by
  rcases cover_pieces p with ⟨z,rfl⟩|⟨y,rfl⟩
  · rw [onBlock] at hp ht
    rw [transport_inside _ _ hp (ht ▸ hp)]
    apply congrArg (inside a hb)
    apply Subtype.ext
    change move up z.val t.val = z.val
    rw [← ht,move_self hp]
  · rw [onCylinder] at ht
    rw [transport_outside,← (show y.2 = t from Subtype.ext ht)]

def regDomain (a : Framing L k q) (hb : 0 < b) (up : Bool) :
    Set (Quadratic.Space a hb × Time) :=
  {p | regular up (height a hb p.1) ∧ regular up p.2.val}

theorem reg_open : IsOpen (regDomain a hb up) :=
  ((regular_open up).preimage ((continuous_height a hb).comp continuous_fst)).inter
    ((regular_open up).preimage (continuous_subtype_val.comp continuous_snd))

theorem transport_continuous :
    ContinuousOn (fun p => transport up p.1 p.2) (regDomain a hb up) := by
  have := hausdorff a hb
  have := isCompact_iff_compactSpace.mp (compactBlock k q b)
  let Q : (block k q b × Time) ⊕ (Right a × Time) → Quadratic.Space a hb × Time :=
    Sum.elim (Prod.map (inside a hb) id) (Prod.map (outside a hb) id)
  have hc : Continuous Q := ((insideEmbedding a hb).continuous.prodMap continuous_id).sumElim
    ((outsideEmbedding a hb).continuous.prodMap continuous_id)
  have hq : IsQuotientMap Q := by
    apply hc.isClosedMap.isQuotientMap hc
    rintro ⟨p,t⟩
    rcases cover_pieces p with ⟨z,rfl⟩|⟨y,rfl⟩
    · exact ⟨.inl (z,t),rfl⟩
    · exact ⟨.inr (y,t),rfl⟩
  rw [hq.continuousOn_isOpen_iff reg_open]
  rintro (p|p) hp
  · apply ContinuousAt.continuousWithinAt
    apply IsOpenEmbedding.inl.continuousAt_iff.mp
    let j : block k q b × Time → Plane k q × ℝ := fun z => (z.1.val,z.2.val)
    have cj : Continuous j := by unfold j;fun_prop
    change j p ∈ moveDomain up k q at hp
    let V := j ⁻¹' moveDomain up k q
    have ho : IsOpen V := move_open.preimage cj
    have h : ContinuousOn (fun z => transport up (inside a hb z.1) z.2) V := by
      rw [continuousOn_iff_continuous_domRestrict]
      let G : V → block k q b := fun z => translateBlock z.val.1 z.val.2
        (up := up) z.property.1 z.property.2
      have hG : Continuous G := by
        apply IsEmbedding.subtypeVal.continuous_iff.mpr
        have hm : ∀ z : V, j z.val ∈ moveDomain up k q := fun z => z.property
        have c := (move_smooth (k := k) (q := q) (up := up)).continuousOn.comp_continuous
          (cj.comp (show Continuous (fun z : V => z.val) from continuous_subtype_val)) hm
        exact c
      convert (insideEmbedding a hb).continuous.comp hG using 1
      funext z
      exact transport_inside z.val.1 z.val.2 (up := up) z.property.1 z.property.2
    exact h.continuousAt (ho.mem_nhds hp)
  · apply ContinuousAt.continuousWithinAt
    apply IsOpenEmbedding.inr.continuousAt_iff.mp
    change ContinuousAt (fun y : Right a × Time => transport up (outside a hb y.1) y.2) p
    simp only [transport_outside]
    exact ((outsideEmbedding a hb).continuous.comp
      (continuous_fst.fst.prodMk continuous_snd)).continuousAt

section Germ
variable {n : ℕ} {s : Set (Euclidean n)} {x : s}
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

def Germ (g : s → E) (x : s) := ambient id s g x

theorem Germ.pair {g : s → E} {h : s → F} (hg : Germ g x) (hh : Germ h x) :
    Germ (fun y => (g y,h y)) x := by
  change ambient (fun z => (z.1,z.2)) s (fun y => (g y,h y)) x
  exact (ambientPair _).mpr ⟨hg,hh⟩

theorem Germ.comp {g : s → E} (hg : Germ g x) {U : Set E} (o : IsOpen U) (h : g x ∈ U)
    {G : E → F} (hG : ContDiffOn ℝ ∞ G U) : Germ (fun y => G (g y)) x :=
  ambient_comp (i := id) (f := g) hg o h hG

theorem Germ.map {g : s → E} (hg : Germ g x) {G : E → F} (hG : ContDiff ℝ ∞ G) :
    Germ (fun y => G (g y)) x := hg.comp isOpen_univ (mem_univ _) hG.contDiffOn

theorem Germ.congr {g h : s → E} (hg : Germ g x) (e : g =ᶠ[𝓝 x] h) : Germ h x :=
  (ambientCongr e).mp hg

theorem Germ.cont {g : s → E} (hg : Germ g x) : ContinuousAt g x :=
  ambientContinuous IsEmbedding.id hg

theorem germ_const (e : E) : Germ (fun _ : s => e) x :=
  ⟨univ,isOpen_univ,mem_univ _,fun _ => e,contDiffOn_const,.rfl⟩

theorem germ_subtype {g : s → E} {V : Set E} (hg : Germ g x)
    (h : ∀ᶠ y in 𝓝 x, g y ∈ V) : ∃ p : s → V, ambient Subtype.val s p x ∧
      ∀ᶠ y in 𝓝 x, (p y).val = g y := by
  classical
  let p (y : s) : V := if h' : g y ∈ V then ⟨_,h'⟩ else ⟨_,h.self_of_nhds⟩
  have e : ∀ᶠ y in 𝓝 x, (p y).val = g y := h.mono fun y hy => by simp [p,hy]
  exact ⟨p,hg.congr (h := fun y => (p y).val) (e.mono fun _ hy => hy.symm),e⟩
end Germ

namespace Band
variable (B : Band a b) {n : ℕ} {s : Set (Euclidean n)} {x : s}

theorem height_plot {g : s → Quadratic.Space a B.hb} (h : B.plots s g x) :
    Germ (height a B.hb ∘ g) x := by
  rcases h with ⟨p,hp,e⟩|⟨_,⟨p,hp,e⟩|⟨p,hp,e⟩⟩
  · have h1 : Germ (B.panelCoord ∘ p) x := hp
    refine (h1.map (G := fun z => z.2.1) (by fun_prop)).congr ?_
    exact e.mono fun y hy => (B.seam_height (p y)).symm.trans (congrArg (height a B.hb) hy)
  · have h1 : Germ (Subtype.val ∘ p) x := hp
    have hf : ContDiff ℝ ∞ (@f k q) := (contDiff_snd.norm_sq ℝ).sub (contDiff_fst.norm_sq ℝ)
    exact (h1.map hf).congr (e.fun_comp (height a B.hb))
  · have h1 : Germ (fun y => (p y).2.val) x := hp.2
    exact h1.congr (e.fun_comp (height a B.hb))

theorem seam_transport (p : B.Panel) (t : Time)
    (hp : regular up p.2.1.val) (ht : regular up t.val) :
    transport up (B.seam p) t = B.seam (p.1,t,p.2.2) := by
  rcases le_total p.2.2.val 0 with hn|hs
  · have hf : f (B.inner ⟨p,hn⟩).val = p.2.1.val :=
      congrArg (fun z => z.2.1) (B.raw_coords p)
    have hr : regular up (f (B.inner ⟨p,hn⟩).val) := hf.symm ▸ hp
    rw [B.minus ⟨p,hn⟩,transport_inside _ _ hr ht,B.minus ⟨(p.1,t,p.2.2),hn⟩]
    exact congrArg (inside a B.hb) (Subtype.ext (move_side p.1 (B.pos p.2.2) p.2.1.val ht))
  · rw [B.plus ⟨p,hs⟩,transport_outside,B.plus ⟨(p.1,t,p.2.2),hs⟩]
    rfl

theorem transport_plot {g : s → Quadratic.Space a B.hb} {t : s → Time}
    (hg : B.plots s g x) (ht : ambient Subtype.val s t x)
    (h : regular up (height a B.hb (g x))) (h' : regular up (t x).val) :
    B.plots s (fun y => transport up (g y) (t y)) x := by
  have htime : Germ (fun y => (t y).val) x := ht
  have he : ∀ᶠ y in 𝓝 x, regular up (height a B.hb (g y)) :=
    (B.height_plot hg).cont.eventually ((regular_open up).eventually_mem h)
  have he' : ∀ᶠ y in 𝓝 x, regular up (t y).val :=
    htime.cont.eventually ((regular_open up).eventually_mem h')
  rcases hg with ⟨p,hp,e⟩|⟨_,⟨p,hp,e⟩|⟨p,hp,e⟩⟩
  · have h1 : Germ (B.panelCoord ∘ p) x := hp
    let q : s → B.Panel := fun y => ((p y).1,t y,(p y).2.2)
    have hq : ambient B.panelCoord s q x :=
      (h1.pair htime).map (G := fun z => (z.1.1,z.2,z.1.2.2)) (by fun_prop)
    refine Or.inl ⟨q,hq,?_⟩
    filter_upwards [he,he',e] with y hy hty ey
    change B.seam (p y) = g y at ey
    rw [← ey,B.seam_height] at hy
    exact (B.seam_transport (p y) (t y) hy hty).symm.trans
      (congrArg (fun z => transport up z (t y)) ey)
  · have h1 : Germ (Subtype.val ∘ p) x := hp
    have hr : ∀ᶠ y in 𝓝 x, regular up (f (p y).val) := by
      filter_upwards [he,e] with y hy ey
      rw [← ey] at hy
      exact hy
    have hm := (h1.pair htime).comp move_open
      (show ((p x).val,(t x).val) ∈ moveDomain up k q from ⟨hr.self_of_nhds,h'⟩) move_smooth
    have hmem : ∀ᶠ y in 𝓝 x, move up (p y).val (t y).val ∈ block k q b :=
      (hr.and he').mono fun y hy => (translateBlock (p y) (t y) hy.1 hy.2).property
    obtain ⟨q,hq,eq⟩ := germ_subtype hm hmem
    refine (B.plots_congr (g := inside a B.hb ∘ q) ?_).mp ((B.inner_matches _ n s q x rfl).mp hq)
    filter_upwards [hr,he',e,eq] with y hy hty ey eqy
    rw [← ey]
    exact (congrArg (inside a B.hb) (Subtype.ext eqy)).trans
      (transport_inside (hb := B.hb) (a := a) (p y) (t y) hy hty).symm
  · let q : s → Right a := fun y => ((p y).1,t y)
    refine (B.plots_congr (g := outside a B.hb ∘ q) ?_).mp
      ((B.outer_matches _ n s q x rfl).mp ⟨hp.1,ht⟩)
    exact e.mono fun y hy => (transport_outside (hb := B.hb) up (p y) (t y)).symm.trans
      (congrArg (fun z => transport up z (t y)) hy)

end Band

abbrev Depth := Ico (0:ℝ) 1

def endTime (up : Bool) : Time := if up then finish else start
def fromDepth (up : Bool) (s : ℝ) : ℝ := if up then 1-s else -1+s
def depth (up : Bool) (t : ℝ) : ℝ := if up then 1-t else 1+t

def timeAt (up : Bool) (s : Depth) : Time :=
  ⟨fromDepth up s.val,by
    cases up <;> simp only [fromDepth,Bool.false_eq_true,ite_false,ite_true,mem_Icc] <;>
      constructor <;> linarith [s.property.1,s.property.2]⟩

theorem end_regular (up : Bool) : regular up (endTime up).val := by
  cases up <;> norm_num [regular,endTime,start,finish]

theorem time_regular (up : Bool) (s : Depth) : regular up (timeAt up s).val := by
  cases up <;> simp [regular,timeAt,fromDepth] <;> linarith [s.property.2]

theorem depth_time (up : Bool) (s : Depth) : depth up (timeAt up s).val = s.val := by
  cases up <;> simp [depth,timeAt,fromDepth]

theorem time_depth (up : Bool) (t : ℝ) : fromDepth up (depth up t) = t := by
  cases up <;> simp [depth,fromDepth]

theorem depth_smooth (up : Bool) : ContDiff ℝ ∞ (depth up) := by
  cases up <;> unfold depth <;> simp <;> fun_prop

theorem time_smooth (up : Bool) : ContDiff ℝ ∞ (fromDepth up) := by
  cases up <;> unfold fromDepth <;> simp <;> fun_prop

theorem height_mem (p : Quadratic.Space a hb) : height a hb p ∈ Time := by
  rcases cover_pieces p with ⟨z,rfl⟩|⟨y,rfl⟩
  · exact z.property.1
  · exact y.2.property

theorem depth_mem {t : ℝ} (ht : t ∈ Time) (hr : regular up t) : depth up t ∈ Ico (0:ℝ) 1 := by
  cases up <;> simp [regular,depth] at hr ⊢ <;> constructor <;> linarith [ht.1,ht.2]

namespace Band
variable (B : Band a b)

structure Mark (up : Bool) (X : Type u) [TopologicalSpace X] (P : Plots X) where
  i : X → Quadratic.Space a B.hb
  emb : IsEmbedding i
  level : range i = {z | height a B.hb z = (endTime up).val}
  test : ∀ x, matchesAt P B.plots i x

def bottomMark : B.Mark false L.X (charts L.smooth) :=
  ⟨incoming a B.hb,incomingEmbedding a B.hb,incomingRange a B.hb,B.incoming_matches⟩

def topMark : B.Mark true (Upper a B.hb) B.upperPlots :=
  ⟨Subtype.val,IsEmbedding.subtypeVal,Subtype.range_val,fun _ _ _ _ _ _ => Iff.rfl⟩

namespace Mark
variable {B} {X : Type u} [TopologicalSpace X] {P : Plots X} (m : B.Mark up X P)

theorem base_height (x : X) : height a B.hb (m.i x) = (endTime up).val :=
  show m.i x ∈ {z | height a B.hb z = (endTime up).val} by rw [← m.level];exact mem_range_self x

theorem base_regular (x : X) : regular up (height a B.hb (m.i x)) := by
  rw [m.base_height]
  exact end_regular _

def endCollar (p : X × Depth) := transport up (m.i p.1) (timeAt up p.2)

theorem end_height (p : X × Depth) :
    height a B.hb (m.endCollar p) = (timeAt up p.2).val :=
  transport_height (m.base_regular p.1) (time_regular _ _)

theorem end_reg (p : X × Depth) : regular up (height a B.hb (m.endCollar p)) := by
  rw [m.end_height]
  exact time_regular _ _

theorem base (x : X) : m.endCollar (x,⟨0,le_rfl,zero_lt_one⟩) = m.i x := by
  apply transport_self (m.base_regular x)
  rw [m.base_height]
  cases up <;> simp [endTime,finish,start,timeAt,fromDepth]

theorem project_base (p : X × Depth) :
    transport up (m.endCollar p) (endTime up) = m.i p.1 :=
  (transport_trans (m.base_regular _) (time_regular _ _) (end_regular _)).trans
    (transport_self (m.base_regular _) (m.base_height _))

theorem project_depth (p : X × Depth) :
    depth up (height a B.hb (m.endCollar p)) = p.2.val := by
  rw [m.end_height,depth_time]

theorem end_range : range m.endCollar = {z | regular up (height a B.hb z)} := by
  ext z
  constructor
  · rintro ⟨p,rfl⟩
    exact m.end_reg p
  · intro h
    change regular up (height a B.hb z) at h
    let s : Depth := ⟨_,depth_mem (height_mem z) h⟩
    have e : height a B.hb z = (timeAt up s).val := (time_depth up _).symm
    obtain ⟨x,hx⟩ := show transport up z (endTime up) ∈ range m.i by
      rw [m.level]
      exact transport_height h (end_regular _)
    refine ⟨(x,s),?_⟩
    change transport up (m.i x) _ = z
    rw [hx,transport_trans h (end_regular _) (time_regular _ _)]
    exact transport_self h e

theorem end_continuous : Continuous m.endCollar := by
  have ct : Continuous (timeAt up) :=
    ((time_smooth up).continuous.comp continuous_subtype_val).subtype_mk _
  have hm : ∀ p : X × Depth, (m.i p.1,timeAt up p.2) ∈ regDomain a B.hb up :=
    fun _ => ⟨m.base_regular _,time_regular _ _⟩
  exact transport_continuous.comp_continuous (m.emb.continuous.prodMap ct) hm

theorem end_open : IsOpenEmbedding m.endCollar := by
  let U := {z | regular up (height a B.hb z)}
  have ho : IsOpen U := (regular_open up).preimage (continuous_height a B.hb)
  let e : X × Depth → U := fun p => ⟨m.endCollar p,m.end_reg p⟩
  have he : Continuous e := m.end_continuous.subtype_mk _
  let g : U → Quadratic.Space a B.hb × ℝ := fun z =>
    (transport up z.val (endTime up),depth up (height a B.hb z.val))
  have cg : Continuous g := by
    have c : Continuous (fun z : U => (z.val,endTime up)) :=
      continuous_subtype_val.prodMk continuous_const
    exact (transport_continuous.comp_continuous c (fun z => ⟨z.property,end_regular up⟩)).prodMk
      ((depth_smooth up).continuous.comp ((continuous_height a B.hb).comp continuous_subtype_val))
  have hg : IsEmbedding e := by
    apply IsEmbedding.of_comp he cg
    rw [show g ∘ e = Prod.map m.i Subtype.val from funext fun p =>
      Prod.ext (m.project_base p) (m.project_depth p)]
    exact m.emb.prodMap IsEmbedding.subtypeVal
  exact ⟨IsEmbedding.subtypeVal.comp hg,by rw [m.end_range];exact ho⟩

theorem end_product :
    openProduct (pair P (ambient Subtype.val)) B.plots m.endCollar := by
  refine ⟨m.end_open,?_⟩
  intro p n s g x _
  constructor
  · rintro ⟨hg,ht⟩
    have hi := (m.test _ n s (Prod.fst ∘ g) x rfl).mp hg
    have he : Germ (fun z => (g z).2.val) x := ht
    exact B.transport_plot (t := timeAt up ∘ Prod.snd ∘ g) hi
      (he.map (time_smooth up)) (m.base_regular _) (time_regular _ _)
  · intro h
    have ht := B.height_plot h
    have hi := B.transport_plot (t := fun _ => endTime up) h
      (germ_const (endTime up).val) (m.end_reg _) (end_regular up)
    refine ⟨(m.test _ n s (Prod.fst ∘ g) x rfl).mpr ?_,?_⟩
    · exact (B.plots_congr (Filter.Eventually.of_forall fun z =>
        m.project_base (g z))).mp hi
    · exact (ht.map (depth_smooth up)).congr (h := fun z => (g z).2.val)
        (Filter.Eventually.of_forall fun z => m.project_depth (g z))

end Mark

open MorseData

def AtlasPlots (S : Manifold (d+1) .halfSpace (Quadratic.Space a B.hb)) : Prop :=
  ∀ {n : ℕ} (s : Set (Euclidean n)) (g : s → Quadratic.Space a B.hb) (x : s),
    charts S s g x ↔ B.plots s g x

theorem height_smooth {S : Manifold (d+1) .halfSpace (Quadratic.Space a B.hb)}
    (H : B.AtlasPlots S) : IsSmoothReal S (height a B.hb) := by
  intro p
  refine ⟨continuousAt_pi.mpr (fun _ => (continuous_height a B.hb).continuousAt),?_⟩
  intro c hc hp
  let z := c p
  have hz : z ∈ c.target := c.map_source hp
  have cp : c.symm z ∈ c.source := c.map_target hz
  have hg : charts S _ c.symm z := by
    refine (DGlue.testChart S hc _ _ _ cp).mpr ⟨c.symm.continuousAt hz,?_⟩
    refine ⟨univ,isOpen_univ,mem_univ _,id,contDiff_id.contDiffOn,?_⟩
    filter_upwards [c.open_target.eventually_mem hz] with y hy
    exact congrArg Subtype.val (c.right_inv hy).symm
  obtain ⟨U,o,hz',G,hG,e⟩ := B.height_plot ((H _ _ _).mp hg)
  refine ⟨U,o,hz',fun v _ => G v,contDiffOn_pi.mpr (fun _ => hG),?_⟩
  filter_upwards [(c.continuousAt hp).eventually e,c.open_source.eventually_mem hp] with y hy hs
  funext i
  exact (show G (c y).val = height a B.hb (c.symm (c y)) from hy).trans
    (congrArg (height a B.hb) (c.left_inv hs))

def line : Set (Euclidean 1) := {v | v 0 ∈ Time}
def clock (v : line) : Time := ⟨v.val 0,v.property⟩
def tick (t : Time) : line := ⟨fun _ => t.val,t.property⟩

theorem clock_plot (t : Time) : ambient Subtype.val line clock (tick t) :=
  ⟨univ,isOpen_univ,mem_univ _,fun v => v 0,by fun_prop,.rfl⟩

theorem constant_plot (p : Quadratic.Space a B.hb) (t : Time) :
    B.plots line (fun _ => p) (tick t) := by
  rcases cover_pieces p with ⟨z,rfl⟩|⟨y,rfl⟩
  · exact (B.inner_matches z 1 line (fun _ => z) (tick t) rfl).mp (germ_const z.val)
  · apply (B.outer_matches y 1 line (fun _ => y) (tick t) rfl).mp
    exact ⟨⟨continuousAt_const,fun c _ _ => germ_const (c y.1.val).val⟩,germ_const y.2.val⟩

theorem curve_of_regular {p : Quadratic.Space a B.hb} {t : Time}
    (hp : height a B.hb p = t.val) (ht : regular up t.val) :
    ∃ g : line → Quadratic.Space a B.hb, B.plots line g (tick t) ∧ g (tick t) = p ∧
      (height a B.hb ∘ g) =ᶠ[𝓝 (tick t)] (fun v => v.val 0) := by
  have hr : regular up (height a B.hb p) := hp.symm ▸ ht
  refine ⟨fun v => transport up p (clock v),
    B.transport_plot (B.constant_plot p t) (clock_plot t) hr ht,transport_self hr hp,?_⟩
  have hc : Continuous (fun v : line => v.val 0) := (continuous_apply 0).comp continuous_subtype_val
  filter_upwards [hc.continuousAt.eventually
    ((regular_open up).eventually_mem (show (tick t).val 0 ∈ {s | regular up s} from ht))]
    with v hv
  exact transport_height (t := clock v) hr hv

theorem curve_of_side (u : Rim k q) {s : ℝ} (hs : 0 < s) (hb' : s ≤ b) (t : Time) :
    ∃ g : line → block k q b, ambient Subtype.val line g (tick t) ∧
      (g (tick t)).val = recover (dirs u,t.val,s) ∧ ∀ v, f (g v).val = v.val 0 := by
  let G := fun v : line => recover (dirs u,v.val 0,s)
  have he (v : line) : f (G v) = v.val 0 ∧ r (G v) = s := by
    have e := coords_recover u (v.val 0) s hs
    exact ⟨congrArg (fun z => z.2.1) e,congrArg (fun z => z.2.2) e⟩
  have hm (v : line) : G v ∈ block k q b :=
    ⟨by rw [(he v).1];exact v.property,(he v).2.le.trans hb'⟩
  refine ⟨fun v => ⟨_,hm v⟩,?_,rfl,fun v => (he v).1⟩
  have ht : Germ (fun v : line => v.val 0) (tick t) := clock_plot t
  exact ((germ_const (dirs u)).pair (ht.pair (germ_const s))).comp
    (isOpen_lt continuous_const continuous_snd.snd) hs (smooth_recover k q)


theorem not_critical_curve {S : Manifold (d+1) .halfSpace (Quadratic.Space a B.hb)}
    (H : B.AtlasPlots S) (t : Time) (g : line → Quadratic.Space a B.hb)
    (hg : B.plots line g (tick t))
    (he : (height a B.hb ∘ g) =ᶠ[𝓝 (tick t)] (fun v => v.val 0)) :
    ¬ IsCritical S (height a B.hb) (g (tick t)) := by
  rintro ⟨c,F,⟨hc,hx,U,o,hu,hF,e⟩,hd⟩
  have h := (H _ _ _).mpr hg
  obtain ⟨V,v,hv,G,hG,eg⟩ := h.2 c hc hx
  let T : ℝ → Euclidean 1 := fun s _ => s
  have ht : Continuous tick := by unfold tick;fun_prop
  have eq : id =ᶠ[𝓝[Time] t.val] F ∘ (G ∘ T) := by
    rw [← map_nhds_subtype_val t]
    apply eventually_map.mpr
    filter_upwards [ht.continuousAt.eventually he,ht.continuousAt.eventually eg,
      ht.continuousAt.eventually (h.1.eventually e)] with s hy hs hf
    exact hy.symm.trans (hf.symm.trans (congrArg F hs.symm))
  have hdG : DifferentiableAt ℝ (G ∘ T) t.val :=
    ((hG.contDiffAt (v.mem_nhds hv)).differentiableAt (by simp)).comp t.val
      (show DifferentiableAt ℝ T t.val by unfold T;fun_prop)
  have hdF : HasFDerivAt F (0 : Euclidean (d+1) →L[ℝ] ℝ) ((G ∘ T) t.val) := by
    rw [show (G ∘ T) t.val = (c (g (tick t))).val from eg.eq_of_nhds,← hd]
    exact ((hF.contDiffAt (o.mem_nhds hu)).differentiableAt (by simp)).hasFDerivAt
  have hz : HasDerivWithinAt id (0:ℝ) Time t.val :=
    (hdF.comp_hasDerivAt t.val hdG.hasDerivAt).hasDerivWithinAt.congr_of_eventuallyEq eq
      (eq.eq_of_nhdsWithin t.property)
  have huniq := uniqueDiffOn_Icc (show (-1:ℝ) < 1 by norm_num) t.val t.property
  exact zero_ne_one ((hz.derivWithin huniq).symm.trans
    ((hasDerivAt_id t.val).hasDerivWithinAt.derivWithin huniq))

def origin (hb : 0 < b) : block k q b :=
  ⟨0,by simp [block,f,r,hb.le]⟩

theorem only_critical {S : Manifold (d+1) .halfSpace (Quadratic.Space a B.hb)}
    (H : B.AtlasPlots S) (p : Quadratic.Space a B.hb) (hc : IsCritical S (height a B.hb) p) :
    p = inside a B.hb (origin B.hb) := by
  let t : Time := ⟨_,height_mem p⟩
  have ex (up : Bool) (h : regular up t.val) : False := by
    obtain ⟨g,hg,eq,he⟩ := B.curve_of_regular (p := p) rfl h
    exact B.not_critical_curve H t g hg he (eq.symm ▸ hc)
  have hz : height a B.hb p = 0 := le_antisymm (not_lt.mp (ex true)) (not_lt.mp (ex false))
  clear ex t
  rcases cover_pieces p with ⟨z,rfl⟩|⟨y,rfl⟩
  · by_cases h : 0 < r z.val
    · obtain ⟨hx,hy,he⟩ := recover_coords z.val h
      let u : Rim k q := (⟨_,hx⟩,⟨_,hy⟩)
      let t : Time := ⟨_,z.property.1⟩
      obtain ⟨g,hg,eg,ef⟩ := curve_of_side u h z.property.2 t
      have e : g (tick t) = z := Subtype.ext (eg.trans he)
      have hh := (B.inner_matches _ 1 _ g (tick t) rfl).mp hg
      apply False.elim
      apply B.not_critical_curve H t _ hh (Eventually.of_forall ef)
      rw [Function.comp_apply,e]
      exact hc
    · have e := le_antisymm (not_lt.mp h) (r_nonneg _)
      rw [onBlock] at hz
      have hv := discriminant z.val
      rw [e,hz] at hv
      norm_num at hv
      apply congrArg (inside a B.hb)
      apply Subtype.ext
      change z.val = 0
      exact Prod.ext (norm_eq_zero.mp (by nlinarith [sq_nonneg ‖z.val.2‖]))
        (norm_eq_zero.mp (by nlinarith [sq_nonneg ‖z.val.1‖]))
  · let g : line → Right a := fun v => (y.1,clock v)
    have hg : cylPlots a line g (tick y.2) :=
      ⟨⟨continuousAt_const,fun c _ _ => germ_const (c y.1.val).val⟩,clock_plot y.2⟩
    exact (B.not_critical_curve H y.2 _ ((B.outer_matches _ 1 _ g _ rfl).mp hg) .rfl hc).elim

def shifted (e : Euclidean (d+1) ≃L[ℝ] Plane k q) (w v : Euclidean (d+1)) : ℝ :=
  f (e (v-w))

theorem shifted_derivative (e : Euclidean (d+1) ≃L[ℝ] Plane k q) (w : Euclidean (d+1)) :
    fderiv ℝ (shifted e w) = fun v => hessian e (v-w) := by
  funext v
  have hf : ContDiff ℝ ∞ (@f k q) := (contDiff_snd.norm_sq ℝ).sub (contDiff_fst.norm_sq ℝ)
  have h := ((hf.comp e.contDiff).differentiable (by simp) (v-w)).hasFDerivAt
  rw [derivative e] at h
  exact (h.comp v ((hasFDerivAt_id (𝕜 := ℝ) v).sub_const w)).fderiv

theorem shifted_hessian (e : Euclidean (d+1) ≃L[ℝ] Plane k q) (w : Euclidean (d+1)) :
    chartHessian (shifted e w) w = hessian e := by
  rw [chartHessian,shifted_derivative]
  exact ((hessian e).hasFDerivAt.comp w ((hasFDerivAt_id (𝕜 := ℝ) w).sub_const w)).fderiv

theorem morse_of_chart {S : Manifold (d+1) .halfSpace (Quadratic.Space a B.hb)}
    (H : B.AtlasPlots S) (e : Euclidean (d+1) ≃L[ℝ] Plane k q)
    (c : ModelChart (d+1) .halfSpace (Quadratic.Space a B.hb))
    (hc : c ∈ S.smoothStructure.val)
    (hx : inside a B.hb (origin B.hb) ∈ c.source)
    (he : ∀ᶠ y in 𝓝 (inside a B.hb (origin B.hb)),
      shifted e (c (inside a B.hb (origin B.hb))).val (c y).val = height a B.hb y) :
    IsMorse S (height a B.hb) ∧ HasIndex S (height a B.hb) (inside a B.hb (origin B.hb)) k ∧
    ∀ y, IsCritical S (height a B.hb) y ↔ y = inside a B.hb (origin B.hb) := by
  let p := inside a B.hb (origin B.hb)
  let w := (c p).val
  have hf : ContDiff ℝ ∞ (@f k q) := (contDiff_snd.norm_sq ℝ).sub (contDiff_fst.norm_sq ℝ)
  have h : HasHessianIn S (height a B.hb) p c (shifted e w) (hessian e) := by
    refine ⟨⟨⟨hc,hx,univ,isOpen_univ,mem_univ _,?_,he⟩,?_⟩,(shifted_hessian e w).symm⟩
    · exact (hf.comp (e.contDiff.comp (contDiff_id.sub contDiff_const))).contDiffOn
    · rw [shifted_derivative]
      change hessian e (w-w) = 0
      rw [sub_self,map_zero]
  refine ⟨⟨B.height_smooth H,?_⟩,⟨_,_,_,h,index_eq e⟩,fun y => ⟨B.only_critical H y,?_⟩⟩
  · intro y hy
    rw [B.only_critical H y hy]
    exact ⟨_,_,_,h,nonsingular e⟩
  · rintro rfl
    exact ⟨_,_,h.1⟩

abbrev TraceChart := ModelChart (d+1) .halfSpace (Quadratic.Space a B.hb)

def ends : Set (Quadratic.Space a B.hb) :=
  {p | height a B.hb p = -1 ∨ height a B.hb p = 1}

def atlas : Set B.TraceChart := {c | DGlue.Tests B.plots c ∧
  ∀ y ∈ c.source, y ∈ B.ends ↔ (c y).val (Fin.last d) = 0}

theorem assemble (cov : SmoothManifolds.AtlasData.IsAtlas B.atlas) :
    ∃ S : Manifold (d+1) .halfSpace (Quadratic.Space a B.hb),
      B.atlas ⊆ S.smoothStructure.val ∧ boundary S = B.ends ∧ B.AtlasPlots S := by
  have := B.countable
  have := hausdorff a B.hb
  apply DGlue.assemble B.plots B.ends cov (fun _ h => h.1) (fun _ h => h.2)
  intro c hc e he x _ hx hy
  let z := c x
  have hz : z ∈ c.target := c.map_source hx
  have h1 := c.map_target hz
  have h2 : c.symm z ∈ e.source := (c.left_inv hx).symm ▸ hy
  have hp : B.plots _ c.symm z := by
    refine (hc.1 _ _ _ h1).mpr ⟨c.symm.continuousAt hz,univ,isOpen_univ,mem_univ _,
      id,contDiff_id.contDiffOn,?_⟩
    filter_upwards [c.open_target.eventually_mem hz] with y h
    exact congrArg Subtype.val (c.right_inv h).symm
  obtain ⟨U,o,hu,F,hF,eq⟩ := ((he.1 _ _ _ h2).mp hp).2
  refine ⟨U,o,hu,F,hF,?_⟩
  filter_upwards [(c.continuousAt hx).eventually eq,c.open_source.eventually_mem hx] with y h h'
  exact h.trans (congrArg (fun z => (e z).val) (c.left_inv h'))

universe v
variable {Z : Type v} [TopologicalSpace Z]

theorem chart_from_open (i : Z → Quadratic.Space a B.hb) (e : Z → ModelSpace (d+1) .halfSpace)
    (hi : IsOpenEmbedding i) (he : IsOpenEmbedding e)
    (test : ∀ z, matchesAt (ambient (fun z => (e z).val)) B.plots i z)
    (face : ∀ z, i z ∈ B.ends ↔ (e z).val (Fin.last d) = 0) (p : Z) :
    ∃ c ∈ B.atlas, i p ∈ c.source ∧ ∀ z, c (i z) = e z := by
  have : Nonempty Z := ⟨p⟩
  let j := hi.toOpenPartialHomeomorph i
  let c := j.symm.trans (he.toOpenPartialHomeomorph e)
  have inv (z : Z) : c (i z) = e z := congrArg e (hi.toOpenPartialHomeomorph_left_inv i)
  have mem {y} (h : y ∈ c.source) : y ∈ range i := by
    have h' : y ∈ j.target := h.1
    simpa [j] using h'
  refine ⟨c,⟨?_,?_⟩,⟨j.map_source (show p ∈ j.source from mem_univ p),mem_univ _⟩,inv⟩
  · intro n s f x hx
    have step (h : ContinuousAt f x) :
        B.plots s f x ↔ ambient (fun y => (c y).val) s f x := by
      let g := j.symm ∘ f
      have eq : i ∘ g =ᶠ[𝓝 x] f := by
        filter_upwards [h.eventually (hi.isOpen_range.eventually_mem (mem hx))] with y hy
        exact hi.toOpenPartialHomeomorph_right_inv i hy
      rw [← B.plots_congr eq,← ambientCongr eq]
      refine (test _ n s g x rfl).symm.trans ?_
      change _ ↔ ambient (fun z => (c (i z)).val) s g x
      simp only [inv]
    exact ⟨fun h => ⟨B.plots_continuous h,(step (B.plots_continuous h)).mp h⟩,
      fun h => (step h.1).mpr h.2⟩
  · intro y hy
    obtain ⟨z,rfl⟩ := mem hy
    rw [inv]
    exact face z

theorem restrict_embedding {Y : Type*} [TopologicalSpace Y] {i : Z → Y}
    (hi : IsEmbedding i) {V : Set Z} (ho : IsOpen V)
    (hr : ∀ z ∈ V, i z ∈ interior (range i)) :
    IsOpenEmbedding (V.domRestrict i) := by
  refine ⟨hi.comp IsEmbedding.subtypeVal,?_⟩
  rw [range_domRestrict]
  obtain ⟨W,hW,h⟩ := hi.isInducing.isOpen_iff.mp ho
  have he : i '' V = W ∩ interior (range i) := by
    ext y
    constructor
    · rintro ⟨z,hz,rfl⟩
      exact ⟨show z ∈ i ⁻¹' W by rw [h]; exact hz,hr z hz⟩
    · rintro ⟨hy,hm⟩
      obtain ⟨z,rfl⟩ := interior_subset hm
      exact ⟨z,by rw [← h];exact hy,rfl⟩
  rw [he]
  exact hW.inter isOpen_interior


abbrev E (d : ℕ) := Euclidean (d+1)

structure Piece (Z : Type v) [TopologicalSpace Z] where
  i : Z → Quadratic.Space a B.hb
  e : Z → E d
  inj : IsEmbedding i
  emb : IsEmbedding e
  tests : ∀ z, matchesAt (ambient e) B.plots i z
  g : E d → ℝ
  height_eq : ∀ z, height a B.hb (i z) = g (e z)

def Piece.Around {B : Band a b} (P : B.Piece Z) (p : Z) : Prop :=
  P.i p ∈ interior (range P.i) ∧
    ∀ᶠ v in 𝓝 (P.e p), P.g v ∈ Time → v ∈ range P.e

structure Flat (g : E d → ℝ) (x : E d) where
  j : OpenPartialHomeomorph (E d) (E d)
  mem : x ∈ j.source
  smooth : ContDiff ℝ ∞ j
  inverse : ContDiffOn ℝ ∞ j.symm j.target
  region : ∀ᶠ v in 𝓝 x,
    (g v ∈ Time ↔ j v ∈ modelSet (d+1) .halfSpace) ∧
    ((g v = -1 ∨ g v = 1) ↔ j v (Fin.last d) = 0)

namespace Piece
variable {B} (P : B.Piece Z) {p : Z}

theorem chart (hp : P.Around p) (D : Flat P.g (P.e p)) :
    ∃ c ∈ B.atlas, P.i p ∈ c.source ∧ ∀ᶠ z in 𝓝 p, (c (P.i z)).val = D.j (P.e z) := by
  have hv : ∀ᶠ v in 𝓝 (P.e p), ∀ z, P.e z = v → P.i z ∈ interior (range P.i) := by
    obtain ⟨W,o,e⟩ := P.emb.isInducing.isOpen_iff.mp
      (isOpen_interior.preimage P.inj.continuous)
    have hm : P.e p ∈ W := show p ∈ P.e ⁻¹' W by rw [e];exact hp.1
    filter_upwards [o.eventually_mem hm] with v h z hz
    change z ∈ P.i ⁻¹' interior _
    rw [← e,mem_preimage,hz]
    exact h
  obtain ⟨U,hU,o,hu⟩ := mem_nhds_iff.mp
    ((D.j.open_source.eventually_mem D.mem).and (D.region.and (hp.2.and hv)))
  let V := P.e ⁻¹' U
  have ov : IsOpen V := o.preimage P.emb.continuous
  have hr (z : V) := hU (show P.e z.val ∈ U from z.property)
  let m : V → ModelSpace (d+1) .halfSpace := fun z =>
    ⟨D.j (P.e z.val),(hr z).2.1.1.mp (by rw [← P.height_eq];exact height_mem _)⟩
  have hem : IsEmbedding m := by
    let l : V → D.j.source := fun z => ⟨P.e z.val,(hr z).1⟩
    have hl : IsEmbedding l := IsEmbedding.subtypeVal.of_comp_iff.mp
      (P.emb.comp IsEmbedding.subtypeVal)
    have h := D.j.isOpenEmbedding_restrict.isEmbedding.comp hl
    exact IsEmbedding.subtypeVal.of_comp_iff.mp h
  have hom : IsOpenEmbedding m := by
    refine ⟨hem,?_⟩
    have h : range m = Subtype.val ⁻¹' (D.j '' U) := by
      ext x
      constructor
      · rintro ⟨z,rfl⟩
        exact ⟨P.e z.val,z.property,rfl⟩
      · rintro ⟨v,hv',he⟩
        obtain ⟨z,rfl⟩ := (hU hv').2.2.1 ((hU hv').2.1.1.mpr (he.symm ▸ x.property))
        exact ⟨⟨z,hv'⟩,Subtype.ext he⟩
    rw [h]
    exact (D.j.isOpen_image_of_subset_source o (fun _ h => (hU h).1)).preimage continuous_subtype_val
  have hi : IsOpenEmbedding (V.domRestrict P.i) :=
    restrict_embedding P.inj ov (fun z hz => (hr ⟨z,hz⟩).2.2.2 z rfl)
  have tests : ∀ z, matchesAt (ambient (fun y => (m y).val)) B.plots (V.domRestrict P.i) z := by
    intro z n s g x _
    refine Iff.trans ?_ (P.tests _ n s (Subtype.val ∘ g) x rfl)
    change ambient (fun y => (m y).val) s g x ↔ ambient (P.e ∘ Subtype.val) s g x
    constructor
    · intro h
      exact ambientMap h D.j.open_target (D.j.map_source (hr (g x)).1) D.inverse
        (fun y => D.j.left_inv (hr y).1)
    · intro h
      exact ambientMap h isOpen_univ (mem_univ _) D.smooth.contDiffOn (fun _ => rfl)
  have face (z : V) : P.i z.val ∈ B.ends ↔ (m z).val (Fin.last d) = 0 := by
    unfold ends
    simp only [mem_ofPred_eq,P.height_eq]
    exact (hr z).2.1.2
  obtain ⟨c,hc,hm,eq⟩ := B.chart_from_open _ _ hi hom tests face ⟨p,hu⟩
  refine ⟨c,hc,hm,?_⟩
  filter_upwards [ov.eventually_mem (show p ∈ V from hu)] with z hz
  exact congrArg Subtype.val (eq ⟨z,hz⟩)
end Piece

def interiorFlat {g : E d → ℝ} (hg : Continuous g) {x : E d} (hx : g x ∈ Ioo (-1:ℝ) 1) :
    Flat g x := by
  let b : E d := (fun _ => 1) - x
  let j := (Homeomorph.addRight b).toOpenPartialHomeomorph
  refine ⟨j,mem_univ _,contDiff_id.add contDiff_const,
    (contDiff_id.sub contDiff_const).contDiffOn,?_⟩
  have h : 0 < (x+b) (Fin.last d) := by simp [b]
  have o : IsOpen {z | 0 < (z+b) (Fin.last d)} :=
    isOpen_lt continuous_const ((continuous_apply _).comp (continuous_id.add continuous_const))
  filter_upwards [o.eventually_mem h,hg.continuousAt.eventually (isOpen_Ioo.eventually_mem hx)]
    with y hy he
  exact ⟨iff_of_true (Ioo_subset_Icc_self he) (le_of_lt hy),
    iff_of_false (not_or_intro he.1.ne' he.2.ne) (ne_of_gt hy)⟩

theorem choose_normal (D : E d →L[ℝ] ℝ) (h : D ≠ 0) :
    ∃ w : E d, w (Fin.last d) = 1 ∧ D w ≠ 0 := by
  let u : E d := fun _ => 1
  by_cases hu : D u = 0
  · obtain ⟨v,hv⟩ : ∃ v, D v ≠ 0 := by
      by_contra! hn
      exact h (ContinuousLinearMap.ext hn)
    refine ⟨v + (1-v (Fin.last d)) • u,?_,?_⟩
    · simp [u]
    · simp [hu,hv]
  exact ⟨u,rfl,hu⟩

theorem straighten (g : E d → ℝ) (hg : ContDiff ℝ ∞ g) (x : E d)
    (hx : fderiv ℝ g x ≠ 0) :
    ∃ j : OpenPartialHomeomorph (E d) (E d), x ∈ j.source ∧
      ContDiff ℝ ∞ j ∧ ContDiffOn ℝ ∞ j.symm j.target ∧ ∀ y, j y (Fin.last d) = g y := by
  let i := Fin.last d
  let P : E d →L[ℝ] ℝ := ContinuousLinearMap.proj i
  let D := fderiv ℝ g x
  obtain ⟨w,hw,hn⟩ := choose_normal D hx
  let T := fun y => y + (g y - P y) • w
  have ht : ContDiff ℝ ∞ T := contDiff_id.add ((hg.sub P.contDiff).smul contDiff_const)
  have hd := (hasFDerivAt_id (𝕜 := ℝ) x).add
    ((((hg.differentiable (by simp)) x).hasFDerivAt.sub P.hasFDerivAt).smul_const w)
  have hi : Function.Injective (fderiv ℝ T x) := by
    change HasFDerivAt T (ContinuousLinearMap.id ℝ (E d) + (D - P).smulRight w) x at hd
    rw [hd.fderiv]
    apply (injective_iff_map_eq_zero _).mpr
    intro v hv
    change v + (D v - P v) • w = 0 at hv
    have h0 : D v = 0 := by
      have h := congrFun hv i
      change v i + (D v - v i) * w (Fin.last d) = 0 at h
      rw [hw] at h
      linarith
    have h1 := congrArg D hv
    rw [map_add,map_smul,map_zero,h0,zero_add,smul_eq_mul] at h1
    rw [h0,(mul_eq_zero.mp h1).resolve_right hn,zero_smul,add_zero] at hv
    exact hv
  obtain ⟨j,hj,e,hj'⟩ := smoothInverse isOpen_univ ht.contDiffOn (mem_univ x) hi
  refine ⟨j,hj,by rw [e];exact ht,hj',?_⟩
  intro y
  rw [e]
  change y i + (g y - y i) * w (Fin.last d) = _
  rw [hw]
  ring

theorem flat_exists (g : E d → ℝ) (hg : ContDiff ℝ ∞ g) (x : E d) (hx : g x ∈ Time)
    (h : g x = -1 ∨ g x = 1 → fderiv ℝ g x ≠ 0) : Nonempty (Flat g x) := by
  by_cases he : g x = -1 ∨ g x = 1
  · rcases he with he|he
    · have hd : fderiv ℝ (fun y => g y + 1) x ≠ 0 := by
        rw [((hg.differentiable (by simp) x).hasFDerivAt.add_const 1).fderiv]
        exact h (.inl he)
      obtain ⟨j,hj,hj',hi,eq⟩ := straighten _ (hg.add contDiff_const) _ hd
      refine ⟨⟨j,hj,hj',hi,?_⟩⟩
      filter_upwards [hg.continuous.continuousAt.eventually
        (isOpen_Iio.eventually_mem (show g x < 1 by linarith))] with y hy
      change (g y ∈ Icc (-1:ℝ) 1 ↔ 0 ≤ j y (Fin.last d)) ∧ _
      rw [eq,mem_Icc]
      change g y < 1 at hy
      constructor <;> constructor
      · rintro ⟨_,_⟩;linarith
      · intro;constructor <;> linarith
      · rintro (h|h) <;> linarith
      · intro;left;linarith
    · have hd : fderiv ℝ (fun y => 1 - g y) x ≠ 0 := by
        rw [((hg.differentiable (by simp) x).hasFDerivAt.const_sub 1).fderiv]
        exact neg_ne_zero.mpr (h (.inr he))
      obtain ⟨j,hj,hj',hi,eq⟩ := straighten _ (contDiff_const.sub hg) _ hd
      refine ⟨⟨j,hj,hj',hi,?_⟩⟩
      filter_upwards [hg.continuous.continuousAt.eventually
        (isOpen_Ioi.eventually_mem (show -1 < g x by linarith))] with y hy
      change (g y ∈ Icc (-1:ℝ) 1 ↔ 0 ≤ j y (Fin.last d)) ∧ _
      rw [eq,mem_Icc]
      change -1 < g y at hy
      constructor <;> constructor
      · rintro ⟨_,_⟩;linarith
      · intro;constructor <;> linarith
      · rintro (h|h) <;> linarith
      · intro;right;linarith
  exact ⟨interiorFlat hg.continuous
    ⟨lt_of_le_of_ne hx.1 (Ne.symm (not_or.mp he).1),lt_of_le_of_ne hx.2 (not_or.mp he).2⟩⟩

end Band
end JointTopology.Quadratic

namespace JointTopology.Quadratic.Band
open HandleData SurgeryData QuadraticData Set Topology Filter MorseData
open SmoothManifolds.ModelData
open scoped ContDiff
universe u
variable {d k q : ℕ} {L : Closed.{u} d} {a : Framing L k q} {b : ℝ}
variable (B : Band a b)

/-- The linear change of coordinates in the block, with the negative summand first. -/
def axes (a : Framing L k q) : E d ≃L[ℝ] Plane k q :=
  ContinuousLinearEquiv.ofFinrankEq (by
    simp [E,Euclidean,QuadraticData.Plane,V,Module.finrank_prod,a.dim])

def central : B.Piece (block k q b) where
  i := inside a B.hb
  e := (axes a).symm ∘ Subtype.val
  inj := insideEmbedding a B.hb
  emb := (axes a).symm.toHomeomorph.isEmbedding.comp IsEmbedding.subtypeVal
  tests := by
    intro z n s g x hx
    refine Iff.trans ?_ (B.inner_matches z n s g x hx)
    constructor
    · intro h
      exact ambientMap h isOpen_univ (mem_univ _) (axes a).contDiff.contDiffOn
        (fun y => (axes a).apply_symm_apply y.val)
    · intro h
      exact ambientMap h isOpen_univ (mem_univ _) (axes a).symm.contDiff.contDiffOn (fun _ => rfl)
  g := f ∘ axes a
  height_eq := fun z => by rw [onBlock,Function.comp_apply,Function.comp_apply,
    ContinuousLinearEquiv.apply_symm_apply]

theorem block_exclusive (z : block k q b) :
    inside a B.hb z ∉ range (outside a B.hb) ↔ r z.val < b := by
  constructor
  · intro h
    refine lt_of_le_of_ne z.property.2 ?_
    intro he
    obtain ⟨hx,hy,hr⟩ := recover_coords z.val (he.symm ▸ B.hb)
    let u : Rim k q := (⟨_,hx⟩,⟨_,hy⟩)
    let t : Time := ⟨f z.val,z.property.1⟩
    apply h
    refine ⟨cylSide a (u,t),((meet a B.hb _ _).mpr ⟨u,?_,rfl⟩).symm⟩
    change z.val = recover ((coords z.val).1,f z.val,b)
    exact hr.symm.trans (congrArg (fun s => recover ((coords z.val).1,f z.val,s)) he)
  · rintro h ⟨p,e⟩
    obtain ⟨u,hu,_⟩ := (meet a B.hb _ _).mp e.symm
    rw [hu] at h
    exact h.ne (congrArg (fun v => v.2.2) (coords_recover u p.2.val b B.hb))

theorem central_around {z : block k q b} (hz : r z.val < b) : B.central.Around z := by
  have := hausdorff a B.hb
  constructor
  · refine mem_interior.mpr ⟨(range (outside a B.hb))ᶜ,?_,
      (isCompact_range (outsideEmbedding a B.hb).continuous).isClosed.isOpen_compl,
      (B.block_exclusive z).mpr hz⟩
    exact fun y hy => (cover_pieces y).resolve_right hy
  · have cr : Continuous (@r k q) := by unfold r;fun_prop
    have h : r (axes a (B.central.e z)) < b := by
      change r (axes a ((axes a).symm z.val)) < b
      rwa [ContinuousLinearEquiv.apply_symm_apply]
    filter_upwards [(cr.comp (axes a).continuous).continuousAt.eventually
      (isOpen_Iio.eventually_mem h)] with v hv hi
    exact ⟨⟨axes a v,hi,le_of_lt hv⟩,(axes a).symm_apply_apply v⟩

theorem block_chart {z : block k q b} (hz : r z.val < b) :
    ∃ c ∈ B.atlas, inside a B.hb z ∈ c.source := by
  have hf : ContDiff ℝ ∞ (@f k q) := (contDiff_snd.norm_sq ℝ).sub (contDiff_fst.norm_sq ℝ)
  have hc : ContDiff ℝ ∞ B.central.g := hf.comp (axes a).contDiff
  have hi : B.central.g (B.central.e z) ∈ Time := by
    rw [← B.central.height_eq]; exact height_mem _
  have hd (h : B.central.g (B.central.e z) = -1 ∨ B.central.g (B.central.e z) = 1) :
      fderiv ℝ B.central.g (B.central.e z) ≠ 0 := by
    intro he
    have e := (critical_iff (axes a) (B.central.e z)).mp he
    rw [e] at h
    change (f (axes a 0) = -1 ∨ f (axes a 0) = 1) at h
    norm_num [f] at h
  obtain ⟨D⟩ := flat_exists _ hc _ hi hd
  obtain ⟨c,hc',hx,_⟩ := B.central.chart (B.central_around hz) D
  exact ⟨c,hc',hx⟩

theorem origin_chart :
    ∃ c ∈ B.atlas, inside a B.hb (origin B.hb) ∈ c.source ∧
      ∀ᶠ y in 𝓝 (inside a B.hb (origin B.hb)),
        shifted (axes a) (c (inside a B.hb (origin B.hb))).val (c y).val = height a B.hb y := by
  let z : block k q b := origin B.hb
  have h0 : B.central.e z = 0 := (axes a).symm.map_zero
  have hz : r z.val < b := by change r (0 : Plane k q) < b; simpa [r] using B.hb
  have hi : B.central.g (B.central.e z) ∈ Ioo (-1:ℝ) 1 := by
    rw [← B.central.height_eq]
    change f (0 : Plane k q) ∈ _
    norm_num [f]
  have hf : Continuous (@f k q) := by unfold f;fun_prop
  let D : Flat B.central.g (B.central.e z) := interiorFlat (hf.comp (axes a).continuous) hi
  obtain ⟨c,hc,hx,he⟩ := B.central.chart (B.central_around hz) D
  refine ⟨c,hc,hx,?_⟩
  change ∀ᶠ y in 𝓝 (B.central.i z), shifted (axes a) (c (B.central.i z)).val (c y).val =
    height a B.hb y
  rw [← B.central.inj.map_nhds_of_mem z (mem_interior_iff_mem_nhds.mp (B.central_around hz).1)]
  apply eventually_map.mpr
  filter_upwards [he] with y hy
  unfold shifted
  rw [hy,he.self_of_nhds,congrArg D.j h0,B.central.height_eq]
  have ed : D.j (B.central.e y) - D.j 0 = B.central.e y := by
    let w : E d := (fun _ => 1) - B.central.e z
    change B.central.e y + w - (0 + w) = _
    simp
  rw [ed]
  rfl

/-- Put the height coordinate last to use product charts on the signed seam. -/
def reorder : B.Strip × Time ≃ₜ B.Panel where
  toFun p := (p.1.1,p.2,p.1.2)
  invFun p := ((p.1,p.2.2),p.2.1)
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

theorem seam_chart (p : B.Panel) :
    ∃ c ∈ B.atlas, B.seam p ∈ c.source := by
  let i := B.seam ∘ B.reorder
  have hi : IsOpenEmbedding i := B.seam_open.comp B.reorder.isOpenEmbedding
  have test : ∀ p, matchesAt (pair (fun s g x => charts L.smooth s (B.signed ∘ g) x)
      (ambient Subtype.val)) B.plots i p := by
    intro z n s g x _
    refine Iff.trans ?_ (B.panel_product.2 _ n s (B.reorder ∘ g) x rfl)
    have h : ambient (fun p => (dirs p.1,p.2.val)) s (Prod.fst ∘ g) x ↔
        charts L.smooth s (B.signed ∘ Prod.fst ∘ g) x :=
      B.signed_matches _ n s (Prod.fst ∘ g) x rfl
    change charts L.smooth s (B.signed ∘ Prod.fst ∘ g) x ∧
      ambient Subtype.val s (Prod.snd ∘ g) x ↔ ambient B.panelCoord s (B.reorder ∘ g) x
    rw [← h]
    unfold panelCoord
    rw [ambientPair (Prod.fst ∘ g),ambientPair (B.reorder ∘ g),
      ambientPair (i := fun z : B.Panel => z.2.1.val)]
    exact ⟨fun h => ⟨h.1.1,h.2,h.1.2⟩,fun h => ⟨⟨h.1,h.2.2⟩,h.2.1⟩⟩
  obtain ⟨c,hp,tc,fc⟩ := QuadraticProduct.chart L B.plots (height a B.hb)
    (fun h => B.plots_continuous h) (fun e => B.plots_congr e) B.signed i
    B.signed_open.isEmbedding hi.isEmbedding (fun z => B.seam_height (B.reorder z))
    test (B.reorder.symm p)
    (by rw [B.signed_open.isOpen_range.interior_eq]; exact mem_range_self _)
    (by rw [hi.isOpen_range.interior_eq]; exact mem_range_self _)
  exact ⟨c,⟨tc,fc⟩,hp⟩

theorem exterior_chart (p : Right a)
    (hp : outside a B.hb p ∉ range (inside a B.hb)) :
    ∃ c ∈ B.atlas, outside a B.hb p ∈ c.source := by
  have hj : p.1.val ∈ interior (range (Subtype.val : complement a → L.X)) := by
    have := L.smooth.topologicalManifold.hausdorff
    have := sphereCompact k
    have := diskCompact q
    refine mem_interior.mpr ⟨(range a.a)ᶜ,?_,
      (isCompact_range a.emb.continuous).isClosed.isOpen_compl,?_⟩
    · exact fun x hx => ⟨⟨x,fun h => hx (image_subset_range _ _ h)⟩,rfl⟩
    · rintro ⟨w,hw⟩
      have hn : 1 ≤ ‖w.2.val‖ := le_of_not_gt (fun h => p.1.property ⟨w,h,hw⟩)
      let u : Rim k q := (w.1,⟨_,w.2.property.antisymm hn⟩)
      exact hp ⟨blockSide B.hb (u,p.2),(meet a B.hb _ _).mpr ⟨u,rfl,hw.symm⟩⟩
  have hi : outside a B.hb p ∈ interior (range (outside a B.hb)) := by
    have := hausdorff a B.hb
    have := isCompact_iff_compactSpace.mp (compactBlock k q b)
    exact mem_interior.mpr ⟨(range (inside a B.hb))ᶜ,fun y hy => (cover_pieces y).resolve_left hy,
      (isCompact_range (insideEmbedding a B.hb).continuous).isClosed.isOpen_compl,hp⟩
  obtain ⟨c,hc,tc,fc⟩ := QuadraticProduct.chart L B.plots (height a B.hb)
    (fun h => B.plots_continuous h) (fun e => B.plots_congr e)
    (Subtype.val : complement a → L.X) (outside a B.hb)
    IsEmbedding.subtypeVal (outsideEmbedding a B.hb) (onCylinder a B.hb)
    B.outer_matches p hj hi
  exact ⟨c,⟨tc,fc⟩,hc⟩

theorem cover : SmoothManifolds.AtlasData.IsAtlas B.atlas := by
  have h : ∀ z, ∃ c ∈ B.atlas, inside a B.hb z ∈ c.source := by
    intro z
    by_cases hz : inside a B.hb z ∈ range (outside a B.hb)
    · obtain ⟨p,e⟩ := hz
      obtain ⟨t,ht⟩ := B.in_seam e.symm
      rw [← ht]
      exact B.seam_chart t
    exact B.block_chart ((B.block_exclusive z).mp hz)
  intro y
  rcases cover_pieces y with ⟨z,rfl⟩|⟨p,rfl⟩
  · exact h z
  by_cases hp : outside a B.hb p ∈ range (inside a B.hb)
  · obtain ⟨z,e⟩ := hp
    rw [← e]
    exact h z
  exact B.exterior_chart p hp

/-- The two marked level sets are precisely the boundary. Both collars
meet this boundary only at depth zero. -/
theorem Mark.inward {B : Band a b} {up : Bool} {X : Type u} [TopologicalSpace X]
    {P : Plots X} (m : B.Mark up X P)
    {S : Manifold (d+1) .halfSpace (Quadratic.Space a B.hb)}
    (hS : boundary S = B.ends) (p : X × Depth) :
    m.endCollar p ∈ boundary S ↔ p.2.val = 0 := by
  rw [hS]
  change (height a B.hb (m.endCollar p) = -1 ∨ height a B.hb (m.endCollar p) = 1) ↔ _
  rw [m.end_height]
  cases up <;> simp only [timeAt,fromDepth,Bool.false_eq_true,ite_true,ite_false]
  · constructor
    · rintro (h|h) <;> linarith [p.2.property.2]
    · intro h; left; linarith
  · constructor
    · rintro (h|h) <;> linarith [p.2.property.2]
    · intro h; right; linarith

def replacement (T : Manifold d .euclidean (Upper a B.hb)) (ht : IsClosedManifold T)
    (htest : @Eq (Plots (Upper a B.hb)) (charts T) B.upperPlots) :
    Replacement a (⟨⟨Upper a B.hb,.euclidean,T⟩,ht⟩ : Closed d) where
  keep := keep a B.hb
  insert := insertWall a B.hb
  kept := (replacementTopology a B.hb).2.1
  inserted := (replacementTopology a B.hb).2.2.1
  keepSmooth := by
    intro x
    change matchesAt _ (charts T) (keep a B.hb) x
    rw [htest]
    exact B.keep_matches x
  insertSmooth := by
    intro x
    change matchesAt _ (charts T) (insertWall a B.hb) x
    rw [htest]
    exact B.insert_matches x
  meet := (replacementTopology a B.hb).2.2.2.2
  quotientMap := (replacementTopology a B.hb).2.2.2.1
  width := B.width
  pos := B.hw
  seam := B.upperSeam
  product := by
    change openProduct _ (charts T) B.upperSeam
    rw [htest]
    exact B.upper_product
  center := B.upper_center
  sides := B.upper_sides

/-- The signed strip and the two marked height levels determine a smooth trace. -/
theorem realize (B : Band a b) : ∃ (M : Closed.{u} d) (C : Cobordism L M), Nonempty (Gluing a b C) := by
  obtain ⟨S,sub,hbound,H⟩ := B.assemble B.cover
  obtain ⟨c,hc,hx,he⟩ := B.origin_chart
  obtain ⟨hm,hi,hcrit⟩ := B.morse_of_chart H (axes a) c (sub hc) hx he
  have hp : @Eq (Plots (Quadratic.Space a B.hb)) (charts S) B.plots := by
    funext n s g x
    exact propext (H s g x)
  have := compactSpace a B.hb
  have := (replacementTopology a B.hb).1
  have upper_range : range (Subtype.val : Upper a B.hb → _) =
      {z | height a B.hb z = 1} := Subtype.range_val
  have disj : Disjoint (range (incoming a B.hb)) (range (Subtype.val : Upper a B.hb → _)) := by
    rw [incomingRange,upper_range]
    refine disjoint_left.mpr ?_
    intro x hl hr
    change height a B.hb x = -1 at hl
    change height a B.hb x = 1 at hr
    linarith
  have all : range (incoming a B.hb) ∪ range (Subtype.val : Upper a B.hb → _) =
      boundary S := by
    rw [incomingRange,upper_range,hbound]
    rfl
  have bot : ∀ x, matchesAt (charts L.smooth) (charts S) (incoming a B.hb) x := by
    rw [hp]
    exact B.incoming_matches
  obtain ⟨T,ht,hj,F,G,ef,eg,sep,cov⟩ := QuadraticFaces.realize L S
    (incoming a B.hb) (Subtype.val : Upper a B.hb → _)
    (incomingEmbedding a B.hb) IsEmbedding.subtypeVal disj all bot
  have htop : @Eq (Plots (Upper a B.hb)) (charts T) B.upperPlots := by
    funext n s g x
    exact propext ((hj _ n s g x rfl).trans (H s (Subtype.val ∘ g) x))
  let W : Body (d+1) := ⟨Quadratic.Space a B.hb,.halfSpace,S⟩
  let M : Closed d := ⟨⟨Upper a B.hb,.euclidean,T⟩,ht⟩
  let C : Cobordism L M := ⟨W,compactSpace a B.hb,F,G,sep,cov⟩
  let R : Replacement a M := B.replacement T ht htop
  let ends : Collared C := by
    refine ⟨⟨1,zero_lt_one,B.bottomMark.endCollar,?_,B.bottomMark.inward hbound,?_⟩,
      ⟨1,zero_lt_one,B.topMark.endCollar,?_,B.topMark.inward hbound,?_⟩⟩
    · intro x
      change B.bottomMark.endCollar _ = F.map x
      rw [ef]
      exact B.bottomMark.base x
    · change openProduct (pair (charts L.smooth) (ambient Subtype.val)) (charts S)
        B.bottomMark.endCollar
      rw [hp]
      exact B.bottomMark.end_product
    · intro x
      change B.topMark.endCollar _ = G.map x
      rw [eg]
      exact B.topMark.base x
    · change openProduct (pair (charts T) (ambient Subtype.val)) (charts S)
        B.topMark.endCollar
      rw [hp,htop]
      exact B.topMark.end_product
  refine ⟨M,C,⟨{
    replacement := R
    inside := inside a B.hb
    outside := outside a B.hb
    innerEmb := insideEmbedding a B.hb
    outerEmb := outsideEmbedding a B.hb
    innerSmooth := ?_
    outerSmooth := ?_
    quotient := quotient a B.hb
    meet := meet a B.hb
    width := B.width
    small := ⟨B.hw,B.small⟩
    seam := B.seam
    smooth := ?_
    minus := fun p h => ⟨B.inner ⟨p,h⟩,(B.minus ⟨p,h⟩).symm,rfl⟩
    collar := B.collar
    product := B.collar_product
    plus := fun p h => B.plus ⟨p,h⟩
    low := ?_
    high := ?_
    left := ?_
    right := ?_
    ends := ends
    height := height a B.hb
    onBlock := onBlock a B.hb
    onCylinder := onCylinder a B.hb
    incoming := B.bottomMark.end_height
    outgoing := B.topMark.end_height
    morse := hm
    critical := ⟨origin B.hb,rfl,hi,hcrit⟩
  }⟩⟩
  · change ∀ z, matchesAt (ambient Subtype.val) (charts S) (inside a B.hb) z
    rw [hp]
    exact B.inner_matches
  · change ∀ z, matchesAt (cylPlots a) (charts S) (outside a B.hb) z
    rw [hp]
    exact B.outer_matches
  · change openProduct (ambient B.panelCoord) (charts S) B.seam
    rw [hp]
    exact B.panel_product
  · intro p
    refine ⟨low B.hb p,rfl,?_⟩
    change inside a B.hb (low B.hb p) = F.map (a.a p)
    rw [ef]
    exact (incoming_cut a B.hb (.inl p)).symm
  · intro p
    refine ⟨high B.hb p,rfl,?_⟩
    change inside a B.hb (high B.hb p) = G.map (insertWall a B.hb p)
    rw [eg]
    rfl
  · intro x
    change outside a B.hb (x,start) = F.map x.val
    rw [ef]
    exact (incoming_cut a B.hb (.inr x)).symm
  · intro x
    change outside a B.hb (x,finish) = G.map (keep a B.hb x)
    rw [eg]
    rfl

end JointTopology.Quadratic.Band

namespace JointTopology.Quadratic
open QuadraticData
universe u

theorem trace : traceType.{u} := by
  intro d k q L _ hq a
  refine ⟨1,zero_lt_one,?_⟩
  intro b hb
  obtain ⟨B⟩ := band_exists a hb.1 hq
  exact B.realize

end JointTopology.Quadratic
