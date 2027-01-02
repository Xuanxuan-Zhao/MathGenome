import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.ConnectionTimeDerivative
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.RicciTimeDerivative

noncomputable section
open scoped Manifold ContDiff
open IndexGeometry.GEO12.Geometry IndexGeometry.GEO12.RicciFlow
open IndexGeometry.GEO12.TensorCalculus IndexGeometry.GEO12.Transport.Native
open IndexGeometry.GEO12.Support.SpatialTimeDerivative
open IndexGeometry.GEO12.ConnectionTimeDerivative
namespace IndexGeometry.GEO12.RicciTimeDerivative
variable {M : Manifold} {g : ℝ → RiemannianMetric M} {U : Set M}
    {I : Set ℝ} {X Y Z W : TangentField M} {t : ℝ} {h : Form M}

set_option maxHeartbeats 1200000

private structure Var (g : ℝ → RiemannianMetric M) (I : Set ℝ) (t : ℝ) (h : Form M) : Prop where
  hi : Convex ℝ I
  hg : SmoothMetrics g I
  ht : t ∈ I
  hn : I.Nontrivial
  dh : ∀ x v w, HasDerivWithinAt (fun s => (g s).g x v w) (h x v w) I t

private lemma post {x : M} {V : ℝ → Tangent M x} {r : Tangent M x}
    (l : Cotangent M x) (hv : HasDerivWithinAt V r I t) :
    HasDerivWithinAt (fun s => l (V s)) (l r) I t := by
  let L : Model M →ₗ[ℝ] ℝ := l
  exact L.toContinuousLinearMap.hasFDerivAt.comp_hasDerivWithinAt t
    (f := (show ℝ → Model M from V)) (f' := (show Model M from r)) hv

private def P (k : RiemannianMetric M) (h : Form M) (x : M) (v w z : Tangent M x) :=
  k.g x z (rate k h x v w)

namespace Var
variable (H : Var g I t h)
include H

private lemma uniq : UniqueDiffWithinAt ℝ I t :=
  uniqueDiffOn_convex H.hi (H.hi.nontrivial_iff_nonempty_interior.mp H.hn) t H.ht

private lemma hsym (x : M) (u v : Tangent M x) : h x u v = h x v u := by
  rw [← (H.dh x u v).derivWithin H.uniq, ← (H.dh x v u).derivWithin H.uniq]
  exact congrArg (fun f => derivWithin f I t) (funext fun s => (g s).symm x u v)

private def B : BilinearField M := fun x => {
  toFun := fun v => {
    toFun := h x v
    map_add' := by
      intro u w
      rw [← (H.dh x v (u+w)).derivWithin H.uniq]
      simp_rw [map_add]
      exact ((H.dh x v u).add (H.dh x v w)).derivWithin H.uniq
    map_smul' := by
      intro c w
      rw [← (H.dh x v (c • w)).derivWithin H.uniq]
      simp only [map_smul, smul_eq_mul, RingHom.id_apply]
      exact ((H.dh x v w).const_mul c).derivWithin H.uniq }
  map_add' := by
    intro a b
    apply LinearMap.ext
    intro w
    change h x (a+b) w = h x a w + h x b w
    rw [← (H.dh x (a+b) w).derivWithin H.uniq]
    simp only [map_add, LinearMap.add_apply]
    exact ((H.dh x a w).add (H.dh x b w)).derivWithin H.uniq
  map_smul' := by
    intro c a
    apply LinearMap.ext
    intro w
    change h x (c • a) w = c * h x a w
    rw [← (H.dh x (c • a) w).derivWithin H.uniq]
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
    exact ((H.dh x a w).const_mul c).derivWithin H.uniq }

private lemma Bs : bilinearOn Set.univ H.B := by
  intro V ho _ X Y hx hy
  exact (spatialRate (F := fun s y => (g s).g y (X y) (Y y))
    (R := fun y => h y (X y) (Y y)) ho H.hi H.ht (H.hg _ ho _ _ hx hy) hx
    (fun y _ => H.dh y _ _)).1 H.hn

private lemma pr (ho : IsOpen U) (hy : VectorFieldOn M U Y) (x : M) (hx : x ∈ U)
    (v z : Tangent M x) :
    HasDerivWithinAt (fun s => (g t).g x z (leviCivita (g s) Y x v))
      (P (g t) h x v (Y x) z) I t :=
  post _ (connectionRate H.hi H.hg H.ht H.dh ho hy x hx v)

private lemma psym (x : M) (v w z : Tangent M x) :
    P (g t) h x v w z = P (g t) h x w v z := by
  have e (a b : Tangent M x) := post ((g t).g x z) (extendRate H.hi H.hg H.ht H.dh x a b)
  unfold P
  rw [← (e v w).derivWithin H.uniq, ← (e w v).derivWithin H.uniq]
  simp_rw [coordinate_symmetry _ x v w]

private def PL (x : M) (w z : Tangent M x) : Cotangent M x where
  toFun v := P (g t) h x v w z
  map_add' a b := by
    have e (v : Tangent M x) : HasDerivWithinAt
        (fun s => (g t).g x z (leviLinear (g s) (diff_extend w) v))
        (P (g t) h x v w z) I t :=
      post _ (extendRate H.hi H.hg H.ht H.dh x v w)
    rw [← (e (a+b)).derivWithin H.uniq]
    simp_rw [map_add]
    exact ((e a).add (e b)).derivWithin H.uniq
  map_smul' c a := by
    have e (v : Tangent M x) : HasDerivWithinAt
        (fun s => (g t).g x z (leviLinear (g s) (diff_extend w) v))
        (P (g t) h x v w z) I t :=
      post _ (extendRate H.hi H.hg H.ht H.dh x v w)
    rw [← (e (c • a)).derivWithin H.uniq]
    simp only [map_smul, smul_eq_mul, RingHom.id_apply]
    exact ((e a).const_mul c).derivWithin H.uniq

private lemma mixed (ho : IsOpen U) (hx : VectorFieldOn M U X)
    (hy : VectorFieldOn M U Y) (hz : VectorFieldOn M U Z) (hw : VectorFieldOn M U W)
    (a : M) (ha : a ∈ U) :
    ContMDiffAt M.model 𝓘(ℝ, ℝ) ∞ (fun y => P (g t) h y (Y y) (Z y) (W y)) a ∧
    HasDerivWithinAt
      (fun s => d (fun y => (g t).g y (W y) (nabla (g s) Y Z y)) a (X a))
      (d (fun y => P (g t) h y (Y y) (Z y) (W y)) a (X a)) I t := by
  let V := U ∩ (extChartAt M.model a).source
  have hv : IsOpen V := ho.inter (isOpen_extChartAt_source a)
  have hm : a ∈ V := ⟨ha, mem_extChartAt_source a⟩
  let F := fun s y => (g t).g y (W y) (nabla (g s) Y Z y)
  have hf : ContMDiffOn (𝓘(ℝ, ℝ).prod M.model) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => F p.1 p.2) (I ×ˢ V) := by
    let b := fun i (p : ℝ × M) => (g t).g p.2 (W p.2) (coordField a i p.2)
    have hb (i) : ContMDiffOn (𝓘(ℝ, ℝ).prod M.model) 𝓘(ℝ, ℝ) ∞ (b i) (I ×ˢ V) :=
      ContMDiffOn.comp ((g t).smooth V hv _ _ (hw.mono Set.inter_subset_left)
        ((extend_smooth a (basis a i)).mono Set.inter_subset_right))
        contMDiffOn_snd (fun _ hp => hp.2)
    let c := fun i (p : ℝ × M) => coframe a i p.2 (nabla (g p.1) Y Z p.2)
    have hs : ContMDiffOn (𝓘(ℝ, ℝ).prod M.model) 𝓘(ℝ, ℝ) ∞
        (fun p => ∑ i, c i p * b i p) (I ×ˢ V) := fun p hp =>
      ContMDiffWithinAt.sum fun i _ =>
        ((ConnectionTimeDerivative.connectionSmooth H.hi H.hg ho hy hz a i) p hp).mul (hb i p hp)
    apply hs.congr
    intro p hp
    unfold F
    exact (congrArg ((g t).g p.2 (W p.2)) (coframe_span hp.2.2
      (nabla (g p.1) Y Z p.2))).symm.trans (by simp only [map_sum, map_smul, smul_eq_mul]; rfl)
  have hd := spatialRate (F := F) (R := fun y => P (g t) h y (Y y) (Z y) (W y))
    hv H.hi H.ht hf (hx.mono Set.inter_subset_left) (fun y hy' => H.pr ho hz y hy'.1 _ _)
  exact ⟨(hd.1 H.hn).contMDiffAt (hv.mem_nhds hm), hd.2 a hm⟩

private lemma smoothP (ho : IsOpen U) (hy : VectorFieldOn M U Y)
    (hz : VectorFieldOn M U Z) (hw : VectorFieldOn M U W) :
    ScalarOn M U (fun y => P (g t) h y (Y y) (Z y) (W y)) :=
  fun a ha => (H.mixed ho hy hy hz hw a ha).1.contMDiffWithinAt

omit H in
private lemma moving {x : M} {V : ℝ → Tangent M x} {r : Tangent M x}
    (L : ℝ → Cotangent M x) (R : Tangent M x → ℝ)
    (hl : ∀ v, HasDerivWithinAt (fun s => L s v) (R v) I t)
    (hv : HasDerivWithinAt V r I t) :
    HasDerivWithinAt (fun s => L s (V s)) (R (V t) + L t r) I t := by
  let c := fun i => (basis x).coord i
  have span (v : Tangent M x) : ∑ i, c i v • basis x i = v := (basis x).sum_repr v
  have hd := HasDerivWithinAt.fun_sum (u := Finset.univ) fun i _ =>
    ((post (c i) hv).sub_const (c i (V t))).mul (hl (basis x i))
  have he (s : ℝ) : L s (V t) + ∑ i, (c i (V s) - c i (V t)) * L s (basis x i) =
        L s (V s) := by
    simp only [← smul_eq_mul, ← map_smul, ← map_sum, sub_smul, Finset.sum_sub_distrib,
      span, map_sub, add_sub_cancel]
  have hh := (hl (V t)).add hd
  simp only [Pi.add_def, Pi.mul_def, sub_self, zero_mul, add_zero, he] at hh
  simpa only [← smul_eq_mul, ← map_smul, ← map_sum, span] using hh

private lemma covP (x : M) (u v w : Tangent M x) :
    cov (g t) h x u v w = P (g t) h x u v w + P (g t) h x u w v := by
  have ho := isOpen_extChartAt_source (I := M.model) x
  have hx := mem_extChartAt_source (I := M.model) x
  have e := extend_smooth (M := M) x
  have hd := (spatialRate (F := fun s y => (g s).g y (extend x v y) (extend x w y))
    (R := fun y => h y (extend x v y) (extend x w y)) ho H.hi H.ht
    (H.hg _ ho _ _ (e v) (e w)) (e u) (fun y _ => H.dh y _ _)).2 x hx
  simp only [extend_self] at hd
  have hm (a b : Tangent M x) := moving (fun s => (g s).g x b) (h x b)
    (H.dh x b) (extendRate H.hi H.hg H.ht H.dh x u a)
  have eq (s : ℝ) := compatible M (g s) _ ho _ _ _ (e u) (e v) (e w) x hx
  simp only [nabla, extend_self] at eq
  simp_rw [(g _).symm x (leviCivita _ _ _ _) w] at eq
  have hh := hd.derivWithin H.uniq
  simp_rw [eq] at hh
  have he := hh.symm.trans (((hm v w).add (hm w v)).derivWithin H.uniq)
  unfold cov P
  rw [H.hsym x (leviCivita _ _ _ _) w]
  linear_combination he

omit H in
private def DP (k : RiemannianMetric M) (h : Form M) (x : M) (u v w z : Tangent M x) :=
  d (fun y => P k h y (extend x v y) (extend x w y) (extend x z y)) x u -
    P k h x (leviCivita k (extend x v) x u) w z -
    P k h x v (leviCivita k (extend x w) x u) z -
    P k h x v w (leviCivita k (extend x z) x u)

private lemma nested (x : M) (u v w z : Tangent M x) :
    HasDerivWithinAt
      (fun s => (g t).g x z (nabla (g s) (extend x u)
        (nabla (g s) (extend x v) (extend x w)) x))
      (DP (g t) h x u v w z +
       P (g t) h x (leviCivita (g t) (extend x v) x u) w z +
       P (g t) h x v (leviCivita (g t) (extend x w) x u) z +
       P (g t) h x u (leviCivita (g t) (extend x w) x v) z) I t := by
  have ho := isOpen_extChartAt_source (I := M.model) x
  have hx := mem_extChartAt_source (I := M.model) x
  have e := extend_smooth (M := M) x
  let V := fun s => nabla (g s) (extend x v) (extend x w)
  have hv (s) := nabla_smooth (g s) ho (e v) (e w)
  have hd := (H.mixed ho (e u) (e v) (e w) (e z) x hx).2
  simp only [extend_self] at hd
  have hr : HasDerivWithinAt (fun s => V s x) (rate (g t) h x v w) I t := by
    simp only [V, nabla, extend_self]
    exact extendRate H.hi H.hg H.ht H.dh x v w
  let L := fun s => ((g t).g x z).comp (leviLinear (g s) (diff_extend u))
  have dl (a : Tangent M x) : HasDerivWithinAt (fun s => L s a) (P (g t) h x a u z) I t :=
    post _ (extendRate H.hi H.hg H.ht H.dh x a u)
  have hm := moving L (fun a => P (g t) h x a u z) dl hr
  let b := leviCivita (g t) (extend x z) x u
  have hh := ((hd.sub (post ((g t).g x b) hr)).add hm).sub (post (L t) hr)
  simp only [Pi.sub_def, Pi.add_def] at hh
  have eq (s) :
      d (fun y => (g t).g y (extend x z y) (V s y)) x u - (g t).g x b (V s x) +
        L s (V s x) - L t (V s x) =
      (g t).g x z (nabla (g s) (extend x u) (V s) x) := by
    have hc := compatible M (g t) _ ho _ _ _ (e u) (e z) (hv s) x hx
    have ht' (r) := torsionFree M (g r) _ ho _ _ (e u) (hv s) x hx
    have he := congrArg ((g t).g x z) ((ht' s).trans (ht' t).symm)
    simp only [map_sub] at he
    change d (fun y => (g t).g y (extend x z y) (V s y)) x (extend x u x) =
      (g t).g x (leviCivita (g t) (extend x z) x (extend x u x)) (V s x) +
      (g t).g x (extend x z x) (nabla (g t) (extend x u) (V s) x) at hc
    rw [extend_self, extend_self] at hc
    rw [hc]
    change _ + (g t).g x z (nabla (g s) (V s) (extend x u) x) -
      (g t).g x z (nabla (g t) (V s) (extend x u) x) = _
    dsimp only [V,b] at *
    linear_combination -he
  change HasDerivWithinAt (fun s => (g t).g x z (nabla (g s) (extend x u) (V s) x)) _ I t
  simp_rw [← eq]
  convert hh using 1
  rw [H.psym x (V t x) u z]
  simp only [DP, V, nabla, extend_self, b, P]
  ring

private lemma curv (x : M) (u v w z : Tangent M x) :
    HasDerivWithinAt
      (fun s => (g t).g x z (curvature (g s) (extend x u) (extend x v) (extend x w) x))
      (DP (g t) h x u v w z - DP (g t) h x v u w z) I t := by
  simp_rw [coordinate_curvature, map_sub]
  convert (H.nested x u v w z).sub (H.nested x v u w z) using 1
  rw [coordinate_symmetry (g t) x u v]
  ring

omit H in
private def Lrate (k : RiemannianMetric M) (h : Form M) : Form M :=
  fun x v w => traceMetric k x fun u z => DP k h x u v w z - DP k h x v u w z

private lemma ric (x : M) (v w : Tangent M x) :
    HasDerivWithinAt (fun s => ricci (g s) x v w) (Lrate (g t) h x v w) I t := by
  let A := fun s u => curvature (g s) (extend x u) (extend x v) (extend x w) x
  have eq (s) : ricci (g s) x v w = traceMetric (g t) x (fun u z => (g t).g x z (A s u)) := by
    unfold ricci traceMetric
    refine Finset.sum_congr rfl fun i _ => ?_
    change (∑ j, (gram (g s) x (basis x))⁻¹ i j * (g s).g x (A s (basis x i)) (basis x j)) = _
    simp_rw [(g t).symm x (basis x _) (A s _)]
    rw [← coord_inverse, ← coord_inverse]
  simp_rw [eq]
  exact HasDerivWithinAt.fun_sum fun i _ => HasDerivWithinAt.fun_sum fun j _ =>
    (H.curv x (basis x i) v w (basis x j)).const_mul ((gram (g t) x (basis x))⁻¹ i j)

private lemma pa (x : M) (a b w z : Tangent M x) :
    P (g t) h x (a+b) w z = P (g t) h x a w z + P (g t) h x b w z :=
  map_add (H.PL x w z) a b

private lemma pm (x : M) (c : ℝ) (a w z : Tangent M x) :
    P (g t) h x (c • a) w z = c * P (g t) h x a w z :=
  map_smul (H.PL x w z) c a

omit H in
private def S (k : RiemannianMetric M) (h : Form M) (x : M) (v w z : Tangent M x) :=
  P k h x v w z - P k h x v z w

private def slice (Z : TangentField M) : BilinearField M := fun x => {
  toFun := fun v => {
    toFun := fun w => S (g t) h x v w (Z x)
    map_add' := by
      intro a b
      unfold S
      rw [H.psym x v (a+b), H.pa, H.psym x a v, H.psym x b v]
      simp only [P, map_add, LinearMap.add_apply]
      ring
    map_smul' := by
      intro c a
      unfold S
      rw [H.psym x v (c • a), H.pm, H.psym x a v]
      simp only [P, map_smul, LinearMap.smul_apply, smul_eq_mul, RingHom.id_apply]
      ring }
  map_add' := by
    intro a b
    apply LinearMap.ext
    intro w
    change S (g t) h x (a+b) w (Z x) = S (g t) h x a w (Z x) + S (g t) h x b w (Z x)
    simp only [S, H.pa]
    ring
  map_smul' := by
    intro c a
    apply LinearMap.ext
    intro w
    change S (g t) h x (c • a) w (Z x) = c * S (g t) h x a w (Z x)
    simp only [S, H.pm, mul_sub] }

private lemma sliceOn (hz : VectorFieldOn M U Z) : bilinearOn U (H.slice Z) := by
  intro V ho hs X Y hx hy
  exact (H.smoothP ho hx hy (hz.mono hs)).sub (H.smoothP ho hx (hz.mono hs) hy)

private def trS (x : M) : Cotangent M x where
  toFun z := traceMetric (g t) x fun v w => S (g t) h x v w z
  map_add' a b := by
    have he (v w : Tangent M x) : S (g t) h x v w (a+b) =
        S (g t) h x v w a + S (g t) h x v w b := by
      unfold S
      rw [H.psym x v (a+b), H.pa, H.psym x a v, H.psym x b v]
      simp only [P, map_add, LinearMap.add_apply]
      ring
    simp only [traceMetric, he, mul_add, Finset.sum_add_distrib]
  map_smul' c a := by
    have he (v w : Tangent M x) : S (g t) h x v w (c • a) = c * S (g t) h x v w a := by
      unfold S
      rw [H.psym x v (c • a), H.pm, H.psym x a v]
      simp only [P, map_smul, LinearMap.smul_apply, smul_eq_mul, mul_sub]
    simp only [traceMetric, he, RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => mul_left_comm _ _ _

private lemma difference (x : M) (z : Tangent M x) :
    (g t).g x z (divTwo (g t) h x) - (g t).g x z (gradient (g t) (contraction (g t) H.B) x) =
      H.trS x z := by
  let k := g t
  let G := gradient k (contraction k H.B)
  have hh : k.g x (divTwo k h x) - k.g x (G x) = H.trS x := by
    apply (basis x).ext
    intro i
    simp only [LinearMap.sub_apply]
    rw [k.symm, k.symm x (G x), divTwo, sharp_basis]
    have he : k.g x (basis x i) (G x) = d (contraction k H.B) x (basis x i) :=
      metricDual M k x (mfderiv M.model 𝓘(ℝ, ℝ) (contraction k H.B) x).toLinearMap _
    rw [he, contraction_derivative k H.B isOpen_univ (Set.mem_univ x) H.Bs]
    let a := basis x i
    change traceMetric (g t) x (fun v w => cov (g t) h x v w a) -
      traceMetric (g t) x (fun v w => cov (g t) h x a v w) =
      traceMetric (g t) x (fun v w => S (g t) h x v w a)
    have he' : traceMetric (g t) x (fun v w => P (g t) h x w a v) =
        traceMetric (g t) x (fun v w => P (g t) h x v a w) :=
      trace_swap (g t) (fun v w => P (g t) h x v a w)
    simp only [H.covP, H.psym x a, S, traceMetric, mul_add, mul_sub,
      Finset.sum_add_distrib, Finset.sum_sub_distrib] at he' ⊢
    linear_combination -he'
  rw [← hh, LinearMap.sub_apply, k.symm x (divTwo k h x), k.symm x (G x)]

private lemma gradSmooth :
    VectorFieldOn M Set.univ (gradient (g t) (contraction (g t) H.B)) := by
  apply smooth_of_metric (g t) isOpen_univ
  intro V ho hs Z hz
  have hf := contraction_smooth (g t) H.B isOpen_univ H.Bs
  apply (directional_smooth ho (hf.mono hs) hz).congr
  intro y _
  exact metricDual M (g t) y (mfderiv M.model 𝓘(ℝ, ℝ) (contraction (g t) H.B) y).toLinearMap _

private lemma divSmooth : VectorFieldOn M Set.univ (divTwo (g t) h) := by
  apply smooth_of_metric (g t) isOpen_univ
  intro V ho hs Z hz
  apply ((contraction_smooth (g t) (H.slice Z) ho (H.sliceOn hz)).add
    ((g t).smooth V ho _ _ hz (H.gradSmooth.mono hs))).congr
  intro y _
  exact sub_eq_iff_eq_add.mp (H.difference y (Z y))

private lemma dSlice (x : M) (u z v w : Tangent M x) :
    DP (g t) h x u v w z - DP (g t) h x u v z w =
      bilinearD (g t) (H.slice (extend x z)) x u v w -
        S (g t) h x v w (leviCivita (g t) (extend x z) x u) := by
  have ho := isOpen_extChartAt_source (I := M.model) x
  have hx := mem_extChartAt_source (I := M.model) x
  have e := extend_smooth (M := M) x
  have hd (a b c) := diff_scalar_on ho hx (H.smoothP ho (e a) (e b) (e c))
  let A := fun a => leviCivita (g t) (extend x a) x u
  change _ = d (fun y => S (g t) h y (extend x v y) (extend x w y) (extend x z y)) x u -
    S (g t) h x (A v) w (extend x z x) - S (g t) h x v (A w) (extend x z x) -
    S (g t) h x v w (A z)
  simp only [DP, S, extend_self, A, d_sub (hd v w z) (hd v z w)]
  ring

private lemma contracted (x : M) (u z : Tangent M x) :
    traceMetric (g t) x (fun v w => DP (g t) h x u v w z - DP (g t) h x u v z w) =
      (g t).g x (leviCivita (g t) (divTwo (g t) h) x u) z -
      (g t).g x (leviCivita (g t) (gradient (g t) (contraction (g t) H.B)) x u) z := by
  have ho := isOpen_extChartAt_source (I := M.model) x
  have hx := mem_extChartAt_source (I := M.model) x
  have e := extend_smooth (M := M) x
  have hD := H.divSmooth.mono (Set.subset_univ (extChartAt M.model x).source)
  have hG := H.gradSmooth.mono (Set.subset_univ (extChartAt M.model x).source)
  let D := divTwo (g t) h
  let G := gradient (g t) (contraction (g t) H.B)
  let a := leviCivita (g t) (extend x z) x u
  have he : contraction (g t) (H.slice (extend x z)) =
      fun y => (g t).g y (extend x z y) (D y) - (g t).g y (extend x z y) (G y) :=
    funext fun y => (H.difference y _).symm
  simp_rw [H.dSlice x u z]
  rw [trace_sub, ← contraction_derivative (g t) _ ho hx (H.sliceOn (e z)), he,
    d_sub (diff_scalar_on ho hx ((g t).smooth _ ho _ _ (e z) hD))
      (diff_scalar_on ho hx ((g t).smooth _ ho _ _ (e z) hG))]
  have hd := compatible M (g t) _ ho _ _ _ (e u) (e z) hD x hx
  have hg := compatible M (g t) _ ho _ _ _ (e u) (e z) hG x hx
  simp only [nabla, extend_self] at hd hg
  change _ - H.trS x a = _
  dsimp only [D,G,a]
  rw [hd,hg, ← H.difference, (g t).symm x z (leviCivita _ _ _ _),
    (g t).symm x z (leviCivita _ _ _ _)]
  ring

private lemma traced (x : M) :
    traceMetric (g t) x (Lrate (g t) h x) = divergence (g t) (divTwo (g t) h) x -
        laplacian (g t) (contraction (g t) H.B) x := by
  unfold Lrate laplacian divergence
  simp only [trace_sub]
  rw [trace_exchange (g t) (fun v w u z => DP (g t) h x u v w z)]
  rw [← trace_sub, ← trace_sub]
  apply congrArg (traceMetric (g t) x)
  funext u z
  rw [← trace_sub]
  exact H.contracted x u z

end Var

theorem ricciRate : Specs.IndexGeometry.GEO12.RicciTimeDerivative.ricciRate := by
  intro M g I t h hi hg ht dh
  by_cases hn : I.Nontrivial
  · have H : Var g I t h := ⟨hi,hg,ht,hn,dh⟩
    exact ⟨Var.Lrate (g t) h, H.ric, H.traced⟩
  let f := fun x => divergence (g t) (divTwo (g t) h) x -
    laplacian (g t) (fun y => traceMetric (g t) y (h y)) x
  refine ⟨fun x v w => (g t).g x v w * (f x / M.dim), ?_, ?_⟩
  · intro x v w
    rw [hasDerivWithinAt_iff_tendsto_slope, (Set.not_nontrivial_iff.mp hn).eq_singleton_of_mem ht]
    simp
  intro x
  by_cases hd : M.dim = 0
  · let : IsEmpty (Fin M.dim) := by rw [hd]; infer_instance
    simp [traceMetric, laplacian, divergence]
  change _ = f x
  have e (i : Fin M.dim) : ∑ j, (gram (g t) x (basis x))⁻¹ i j *
      (g t).g x (basis x i) (basis x j) = 1 := by
    rw [← coord_inverse]
    simp
  simp only [traceMetric, ← mul_assoc, ← Finset.sum_mul, e, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  exact mul_div_cancel₀ _ (by exact_mod_cast hd)

end IndexGeometry.GEO12.RicciTimeDerivative
