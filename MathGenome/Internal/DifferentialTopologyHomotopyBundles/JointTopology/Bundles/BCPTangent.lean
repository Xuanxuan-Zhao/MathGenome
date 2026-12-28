import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.BCPTangent
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BProjectiveSmooth
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Tangent.Bundle
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Prod

noncomputable section
namespace JointTopology.Bundles.Projective.CP
open SmoothManifolds.TangentBundleData SmoothManifolds.TangentData
open scoped ContDiff ComplexConjugate Topology
variable {m : ℕ} {p : X m} {i j : Fin (m+1)}

def unit (h : p ∈ domain i) : p.space :=
  (pivot_linear i p h).choose.symm 1

lemma one (h : p ∈ domain i) : inc p (unit h) i = 1 := by
  change (unit h).val i.val = 1
  rw [← (pivot_linear i p h).choose_spec (unit h)]
  exact LinearEquiv.apply_symm_apply _ _

lemma span (h : p ∈ domain i) (x : p.space) : inc p x i • unit h = x := by
  apply Subtype.ext
  apply pivot_inj i p h (Submodule.coe_mem _) x.property
  change inc p (inc p x i • unit h) i = inc p x i
  rw [map_smul, Pi.smul_apply, one, smul_eq_mul, mul_one]

lemma uniq (h : p ∈ domain i) {x : p.space} (hx : inc p x i = 1) : x = unit h := by
  simpa [hx] using (span h x).symm

def up (i : Fin (m+1)) (z : Z m) : V m := i.insertNth 0 z

def gmap (h : p ∈ domain i) : V m →ₗ[ℂ] Z m where
  toFun := graph i (inc p (unit h))
  map_add' := by intros; ext; simp [graph]; ring
  map_smul' := by intros; ext; simp [graph]; ring

lemma radial (h : p ∈ domain i) (w : V m) :
    up i (gmap h w) + w i • inc p (unit h) = w := by
  funext k
  induction k using Fin.succAboveCases i with
  | _ => simp [up, gmap, graph, one, mul_comm]

def descendQ (h : p ∈ domain i) : (V m ⧸ L p) →ₗ[ℂ] Z m :=
  (L p).liftQ (gmap h) (by
    rintro _ ⟨x,rfl⟩
    apply LinearMap.mem_ker.mpr
    conv_lhs => rw [← span h x, map_smul, map_smul]
    suffices gmap h (inc p (unit h)) = 0 by rw [this, smul_zero]
    ext; simp [gmap,graph,one])

lemma qinj (h : p ∈ domain i) : Function.Injective (descendQ h) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro y hy
  obtain ⟨w,rfl⟩ := (LinearMap.range_eq_top.mp (L p).range_mkQ) y
  change gmap h w = 0 at hy
  have r := radial h w
  rw [hy, show up i (0 : Z m) = 0 by
        ext k; induction k using Fin.succAboveCases i <;> simp [up], zero_add] at r
  rw [← LinearMap.mem_ker, Submodule.ker_mkQ]
  exact ⟨w i • unit h, by rw [map_smul, r]⟩

def Q (h : p ∈ domain i) : H p ≃ₗ[ℂ] Z m :=
  LinearEquiv.ofBijective
    (show H p →ₗ[ℂ] Z m from
      { toFun := fun a => descendQ h (a (unit h))
        map_add' := by intros; simp
        map_smul' := by intros; simp }) (by
          constructor
          · intro a b e
            have he : a (unit h) = b (unit h) := qinj h e
            apply LinearMap.ext
            intro x
            rw [← span h x, map_smul, map_smul, he]
          · intro z
            let l := (LinearMap.proj i).comp (inc p)
            refine ⟨l.smulRight ((L p).mkQ (up i z)), ?_⟩
            change descendQ h (inc p (unit h) i • (L p).mkQ (up i z)) = z
            rw [one, one_smul]
            change gmap h (up i z) = z
            ext; simp [gmap,graph,up])

lemma Q_apply (h : p ∈ domain i) (a : H p) (w : V m)
    (hw : a (unit h) = (L p).mkQ w) : Q h a = graph i (inc p (unit h)) w := by
  change descendQ h (a _) = _
  rw [hw]
  rfl

def dot (x : V m) : V m →ₗ[ℂ] ℂ where
  toFun w := ∑ k, w k * conj (x k)
  map_add' := by intros; simp [add_mul, Finset.sum_add_distrib]
  map_smul' := by intros; simp [mul_assoc, Finset.mul_sum]

lemma dot_ne {x : V m} (hx : x i = 1) : dot x x ≠ 0 := by
  change ∑ k, x k * conj (x k) ≠ 0
  simp only [Complex.mul_conj, ← Complex.ofReal_sum, ne_eq, Complex.ofReal_eq_zero]
  exact ne_of_gt (Finset.sum_pos' (fun k _ => Complex.normSq_nonneg _)
    ⟨i, Finset.mem_univ _, by simp [hx]⟩)

def coeff (x : V m) : V m →ₗ[ℂ] ℂ := (dot x x)⁻¹ • dot x

lemma self {x : V m} (hx : x i = 1) : coeff x x = 1 :=
  inv_mul_cancel₀ (dot_ne hx)

lemma rescale (x w : V m) (c : ℂ) (hc : c ≠ 0) :
    coeff (c • x) (c • w) = coeff x w := by
  have hd (v : V m) : dot (c • x) (c • v) = (c * conj c) * dot x v := by
    simp only [dot, LinearMap.coe_mk, AddHom.coe_mk, Pi.smul_apply, smul_eq_mul,
      map_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intros; ring
  simp only [coeff, LinearMap.smul_apply, smul_eq_mul, hd, mul_inv_rev]
  rw [← mul_inv_rev, mul_assoc, ← mul_assoc (c * conj c)⁻¹, inv_mul_cancel₀ (mul_ne_zero hc
    (by simpa using hc)), one_mul]

def atFrame (x : p.space) : D p →ₗ[ℂ] V m where
  toFun a := ev a x
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def project (p : X m) : D p →ₗ[ℂ] H p where
  toFun a := (L p).mkQ.comp (LinearMap.pi a)
  map_add' := by intros; apply LinearMap.ext; intro; exact map_add (L p).mkQ _ _
  map_smul' := by intros; apply LinearMap.ext; intro; exact map_smul (L p).mkQ _ _

def base (p : X m) := (domain_cover p).choose
lemma covers (p : X m) : p ∈ domain (base p) := (domain_cover p).choose_spec

def trace (p : X m) : D p →ₗ[ℂ] ℂ :=
  (coeff (inc p (unit (covers p)))).comp (atFrame (unit (covers p)))

lemma trace_eq (h : p ∈ domain i) (a : D p) :
    trace p a = coeff (inc p (unit h)) (ev a (unit h)) := by
  let x := unit (covers p)
  have hc : inc p x i ≠ 0 := by
    intro he
    have hh := span h x
    rw [he, zero_smul] at hh
    have hx : inc p x (base p) = 1 := one _
    rw [← hh, map_zero, Pi.zero_apply] at hx
    exact zero_ne_one hx
  change coeff (inc p x) (ev a x) = _
  rw [← span h x, map_smul, show ev a (inc p x i • unit h) = inc p x i • ev a (unit h)
    from map_smul (LinearMap.pi a) _ _, rescale _ _ _ hc]

lemma eval_inj (h : p ∈ domain i) : Function.Injective (atFrame (unit h)) := by
  intro a b e
  funext k
  apply LinearMap.ext
  intro x
  rw [← span h x, map_smul, map_smul]
  exact congrArg (inc p x i • ·) (congrFun e k)

lemma eval_onto (h : p ∈ domain i) (w : V m) : ∃ a : D p, ev a (unit h) = w := by
  refine ⟨fun k => w k • ((LinearMap.proj i).comp (inc p)), ?_⟩
  funext k
  change w k * inc p (unit h) i = _
  rw [one,mul_one]

def liftV (i : Fin (m+1)) (x : V m) (z : Z m) (c : ℂ) :=
  up i z + (c - coeff x (up i z)) • x

lemma recover (h : p ∈ domain i) (w : V m) :
    liftV i (inc p (unit h)) (gmap h w) (coeff (inc p (unit h)) w) = w := by
  have e := congrArg (coeff (inc p (unit h))) (radial h w)
  rw [map_add, map_smul, self (one h), smul_eq_mul, mul_one] at e
  unfold liftV
  rw [← e, add_sub_cancel_left]
  exact radial h w

lemma graph_lift (h : p ∈ domain i) (z : Z m) (c : ℂ) :
    gmap h (liftV i (inc p (unit h)) z c) = z := by
  have hz : gmap h (inc p (unit h)) = 0 := by ext; simp [gmap,graph,one]
  unfold liftV
  rw [map_add, map_smul, hz, smul_zero, add_zero]
  ext; simp [gmap,graph,up]

lemma Q_project (h : p ∈ domain i) (a : D p) :
    Q h (project p a) = gmap h (ev a (unit h)) := Q_apply h _ _ rfl

def S (p : X m) : D p ≃ₗ[ℂ] H p × ℂ :=
  LinearEquiv.ofBijective ((project p).prod (trace p)) (by
    have h := covers p
    constructor
    · intro a b e
      have e₁ : project p a = project p b := congrArg Prod.fst e
      have e₂ : trace p a = trace p b := congrArg Prod.snd e
      have eq := congrArg (Q h) e₁
      rw [Q_project,Q_project] at eq
      rw [trace_eq h,trace_eq h] at e₂
      apply eval_inj h
      change ev a _ = ev b _
      exact (recover h _).symm.trans (by rw [eq,e₂,recover])
    · rintro ⟨b,c⟩
      obtain ⟨a,ha⟩ := eval_onto h (liftV _ (inc p (unit h)) (Q h b) c)
      refine ⟨a, Prod.ext ?_ ?_⟩
      · change project p a = b
        apply (Q h).injective
        rw [Q_project, ha, graph_lift]
      · change trace p a = c
        rw [trace_eq h, ha, liftV, map_add, map_smul, self (one h), smul_eq_mul,
          mul_one, add_sub_cancel])

lemma S_scalar (p : X m) (c : ℂ) : S p (scalar p c) = (0,c) := by
  have h := covers p
  apply Prod.ext
  · change project p (scalar p c) = 0
    apply LinearMap.ext
    intro x
    change (L p).mkQ (c • inc p x) = 0
    rw [← LinearMap.mem_ker, Submodule.ker_mkQ]
    exact ⟨c • x, map_smul _ _ _⟩
  · change trace p (scalar p c) = c
    rw [trace_eq h]
    change coeff _ (c • inc p (unit h)) = c
    rw [map_smul,self (one h),smul_eq_mul,mul_one]

lemma unit_val (h : p ∈ domain i) : inc p (unit h) = (Projective.insert i (affine i p)).val := by
  funext k
  induction k using Fin.succAboveCases i with
  | x => simp [one]
  | p k =>
    rw [insert_other, affine, affine_formula i p _ (unit h).property
      (show (unit h).val i.val ≠ 0 from (one h).trans_ne one_ne_zero)]
    change _ = inc p (unit h) _ / inc p (unit h) i
    rw [one,div_one]

def F (i : Fin (m+1)) (t : Z m × V m) :=
  (graph i (Projective.insert i t.1).val t.2, coeff (Projective.insert i t.1).val t.2)

def R (i : Fin (m+1)) (t : Z m × (Z m × ℂ)) :=
  liftV i (Projective.insert i t.1).val t.2.1 t.2.2

section
variable {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
  {x w : A → V m}
lemma smoothDot (hx : ContDiff ℝ ∞ x) (hw : ContDiff ℝ ∞ w) :
    ContDiff ℝ ∞ (fun t => dot (x t) (w t)) := by
  change ContDiff ℝ ∞ (fun t => ∑ k, w t k * conj (x t k))
  apply ContDiff.sum
  intro k _
  exact (contDiff_pi.mp hw k).mul (Complex.conjCLE.contDiff.comp (contDiff_pi.mp hx k))

lemma smoothCoeff (hx : ContDiff ℝ ∞ x) (hw : ContDiff ℝ ∞ w) (hi : ∀ t, x t i = 1) :
    ContDiff ℝ ∞ (fun t => coeff (x t) (w t)) :=
  ((smoothDot hx hx).inv (fun t => dot_ne (hi t))).mul (smoothDot hx hw)

lemma smoothInsert (i : Fin (m+1)) :
    ContDiff ℝ ∞ (fun z : Z m => (Projective.insert i z).val) :=
  contDiff_pi.mpr fun k => (insert_smooth i k).restrict_scalars ℝ

lemma smoothUp (i : Fin (m+1)) : ContDiff ℝ ∞ (up i) := by
  apply contDiff_pi.mpr
  intro k
  induction k using Fin.succAboveCases i <;> simp [up] <;> fun_prop

lemma smoothF (i : Fin (m+1)) : ContDiff ℝ ∞ (F i) := by
  unfold F
  apply ContDiff.prodMk
  · apply contDiff_pi.mpr
    intro k
    simp only [graph,insert_other]
    fun_prop
  · exact smoothCoeff ((smoothInsert i).comp contDiff_fst) contDiff_snd
      (i := i) (fun _ => insert_i _ _)

lemma smoothR (i : Fin (m+1)) : ContDiff ℝ ∞ (R i) := by
  have hx : ContDiff ℝ ∞ (fun t : Z m × (Z m × ℂ) => (Projective.insert i t.1).val) :=
    (smoothInsert i).comp contDiff_fst
  have hw : ContDiff ℝ ∞ (fun t : Z m × (Z m × ℂ) => up i t.2.1) :=
    (smoothUp i).comp (contDiff_fst.comp contDiff_snd)
  exact hw.add (((contDiff_snd.comp contDiff_snd).sub (smoothCoeff hx hw
    (i := i) (fun _ => insert_i _ _))).smul hx)
end

def curve (i : Fin (m+1)) (x w : V m) (t : ℝ) : Z m :=
  fun k => (x + t • w) (i.succAbove k) / (x + t • w) i

lemma velocity (h : p ∈ domain i) (a : D p) (x : p.space) (hx : inc p x i ≠ 0) :
    HasDerivAt (curve i (inc p x) (ev a x)) (Q h (project p a)) 0 := by
  have d (k : Fin (m+1)) :
      HasDerivAt (fun t : ℝ => (inc p x + t • ev a x) k) (ev a x k) 0 := by
    have hd := ((hasDerivAt_const (0 : ℝ) (inc p x k)).add
      ((hasDerivAt_id' (0 : ℝ)).smul_const (ev a x k)))
    rw [zero_add, one_smul] at hd
    exact hd
  apply hasDerivAt_pi.mpr
  intro k
  have e := (d (i.succAbove k)).fun_div (d i) (by simpa)
  rw [Q_project]
  simp only [zero_smul,add_zero] at e
  convert e using 1
  · rfl
  change graph i (inc p (unit h)) (ev a (unit h)) k = _
  have ex : inc p x = inc p x i • inc p (unit h) := by
    rw [← map_smul,span]
  have ew : ev a x = inc p x i • ev a (unit h) := by
    change LinearMap.pi a x = _ • LinearMap.pi a (unit h)
    rw [← map_smul,span]
  rw [eq_div_iff (pow_ne_zero _ hx)]
  rw [ew, congrFun ex (i.succAbove k)]
  simp only [graph, Pi.smul_apply,smul_eq_mul]
  ring

lemma change_curve (i j : Fin (m+1)) (x w : V m) (hx : x i ≠ 0) :
    (fun t => changeCoords i j (curve i x w t)) =ᶠ[𝓝 0] curve j x w := by
  have hc : Continuous (fun t : ℝ => (x + t • w) i) := by fun_prop
  filter_upwards [hc.continuousAt.eventually_ne (show (x + (0 : ℝ) • w) i ≠ 0 by simpa)]
    with t ht
  let u : NZ ℂ m := ⟨x + t • w, fun h => ht (congrFun h i)⟩
  have hu (k : Fin (m+1)) : curve k x w t = affine k (line u) := by
    funext l
    rw [affine,ratio_line]
    rfl
  rw [hu,hu,changeCoords,insert_affine _ _ ((line_domain _ _).mpr ht)]

open SmoothManifolds.ModelData
variable (e : Z m ≃L[ℝ] Euclidean (m*2))

lemma curve_zero (h : p ∈ domain i) (w : V m) :
    curve i (inc p (unit h)) w 0 = affine i p := by
  funext k
  simp only [curve,zero_smul,add_zero,one,div_one]
  rw [unit_val,insert_other]

lemma derivative_change (h : p ∈ domain i) (k : p ∈ domain j) (a : D p) :
    e (Q k (project p a)) =
    fderiv ℝ (realChange e i j) (e (affine i p)) (e (Q h (project p a))) := by
  have hi : inc p (unit h) i ≠ 0 := by rw [one]; simp
  have hj : inc p (unit h) j ≠ 0 := by
    rw [unit_val]
    apply (line_domain j _).mp
    rwa [insert_affine i p h]
  have hp : e (affine i p) ∈ overlap e i j := by
    unfold overlap
    simp only [Set.mem_ofPred_eq,ContinuousLinearEquiv.symm_apply_apply]
    rwa [unit_val] at hj
  have hs : ContDiffOn ℝ ∞ (realChange e i j) (overlap e i j) :=
    e.contDiff.comp_contDiffOn (((change_smooth i j).restrict_scalars ℝ).comp
      e.symm.contDiff.contDiffOn fun _ h' => h')
  have hd := (hs.contDiffAt ((overlap_open e i j).mem_nhds hp)).differentiableAt
    (by simp)
  have di := e.hasFDerivAt.comp_hasDerivAt (0 : ℝ) (velocity h a _ hi)
  have dj := e.hasFDerivAt.comp_hasDerivAt (0 : ℝ) (velocity k a _ hj)
  have dc := hd.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) di (by
    simp only [Function.comp_apply,curve_zero])
  apply dj.unique
  apply dc.congr_of_eventuallyEq
  filter_upwards [change_curve i j _ (ev a (unit h)) hi] with t ht
  simp only [Function.comp_apply,realChange,ContinuousLinearEquiv.symm_apply_apply,ht]

variable (B : TangentBundleStructure (model e))

def coord (h : p ∈ domain i) :=
  B.fiberCoordinates.equiv (chart e i) (chart_mem e i) p h

def E (p : X m) : TangentSpace (model e) p ≃ₗ[ℝ] H p :=
  ((coord e B (covers p)).trans e.symm.toLinearEquiv).trans
    ((Q (covers p)).symm.restrictScalars ℝ)

lemma intrinsic_change (h : p ∈ domain i) (k : p ∈ domain j)
    (v : TangentSpace (model e) p) :
    coord e B k v =
      fderiv ℝ (realChange e i j) (e (affine i p)) (coord e B h v) := by
  have hp : (chart e i p).val ∈ overlap e i j := by
    apply (line_domain j _).mp
    change (chart e i).symm (chart e i p) ∈ domain j
    rwa [(chart e i).left_inv h]
  have hs : ContDiffOn ℝ ∞ (realChange e i j) (overlap e i j) :=
    e.contDiff.comp_contDiffOn (((change_smooth i j).restrict_scalars ℝ).comp
      e.symm.contDiff.contDiffOn fun _ h' => h')
  exact SmoothManifolds.TangentBundle.transition_jacobian (model e) B.fiberCoordinates
    _ _ (chart_mem e i) (chart_mem e j) p h k _ _ (overlap_open e i j) hp hs (by
      filter_upwards [(chart e i).open_source.mem_nhds h] with q hq
      change (chart e j ((chart e i).symm (chart e i q))).val = _
      rw [(chart e i).left_inv hq]) v

lemma compatible (k : p ∈ domain j) (v : TangentSpace (model e) p) :
    Q k (E e B p v) = e.symm (coord e B k v) := by
  have h := covers p
  have h₀ : Q h (E e B p v) = e.symm (coord e B h v) :=
    (Q h).apply_symm_apply _
  obtain ⟨a,ha⟩ := (S p).surjective (E e B p v,0)
  have he : project p a = E e B p v := congrArg Prod.fst ha
  have hd := derivative_change e h k a
  rw [he,h₀,ContinuousLinearEquiv.apply_symm_apply,← intrinsic_change e B h k] at hd
  exact e.eq_symm_apply.mpr hd

lemma reverse_formula (h : p ∈ domain i) (b : H p × ℂ) :
    R i (affine i p, Q h b.1, b.2) = ev ((S p).symm b) (unit h) := by
  obtain ⟨a,rfl⟩ := (S p).surjective b
  rw [LinearEquiv.symm_apply_apply]
  change liftV i (Projective.insert i (affine i p)).val (Q h (project p a)) (trace p a) = _
  rw [← unit_val h, Q_project, trace_eq h, recover]

theorem stable : stableType := by
  intro m
  let e := interleave m
  obtain ⟨B⟩ := SmoothManifolds.TangentBundle.exists_bundle (model e)
  refine ⟨geometry e, B, E e B, S, fun _ _ _ => rfl, S_scalar, ?_⟩
  intro i
  refine ⟨F i,R i,smoothF i,smoothR i,?_⟩
  intro p hp
  have h : p ∈ domain i := hp
  refine ⟨Q h, compatible e B h, ?_⟩
  intro x hx
  rw [uniq h hx]
  refine ⟨Q_apply h, ?_⟩
  change (∀ a, F i (e.symm (e (affine i p)), ev a (unit h)) =
    (Q h (project p a),trace p a)) ∧
    (∀ b, R i (e.symm (e (affine i p)), Q h b.1, b.2) = ev ((S p).symm b) (unit h))
  rw [ContinuousLinearEquiv.symm_apply_apply]
  refine ⟨?_,reverse_formula h⟩
  intro a
  rw [Q_project,trace_eq h]
  unfold F
  simp only [← unit_val h]
  rfl

end JointTopology.Bundles.Projective.CP
