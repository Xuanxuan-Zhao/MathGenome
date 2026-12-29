import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.D01_06
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.GreenCorrection
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.HalfUniqueness

noncomputable section
open MeasureTheory Filter Set
namespace JointExpansions.AN19.Flat.Green
open Trace Trace.System
variable {n : ℕ}
set_option maxHeartbeats 800000

private lemma graph_ext {u v : H2 n} (h : U u = U v) : u = v := by
  have uniq {a b x y : L2 n} {i : Fin (n+1)} (ha : weakPartial i a x)
      (hb : weakPartial i b y) (e : a = b) : x = y := by
    apply weak_unique
    intro φ hp hc hs
    rw [ha φ hp hc hs,hb φ hp hc hs,e]
  have e (i) := uniq (u.val.1.property i) (v.val.1.property i) h
  exact Subtype.ext (Prod.ext (Subtype.ext (Prod.ext h (funext e)))
    (funext fun i => funext fun j => uniq (u.property i j) (v.property i j) (e j)))

private lemma weak_scale (c : ℂ) {a b : L2 n} {i : Fin (n+1)}
    (h : weakPartial i a b) : weakPartial i (c • a) (c • b) := by
  intro φ hp hc hs
  have aux (x : L2 n) (ψ : E (n+1) → ℂ) :
      (∫ t, (c • x : L2 n) t * ψ t ∂volumeX n) =
      c * ∫ t, x t * ψ t ∂volumeX n := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_smul c x] with t ht
    rw [ht,Pi.smul_apply,smul_eq_mul,mul_assoc]
  rw [aux,aux,h φ hp hc hs,mul_neg]

private def scaleGraph (c : ℂ) (u : H2 n) : H2 n :=
  ⟨(⟨(c • U u,fun i => c • u.val.1.val.2 i),
    fun i => weak_scale c (u.val.1.property i)⟩,
    fun i j => c • u.val.2 i j),fun i j => weak_scale c (u.property i j)⟩

private lemma endpoint_scale (c : ℂ) {f g a b : ℝ → ℂ} {z : ℂ}
    (h : sliceEndpoint f g z) (ha : a =ᵐ[halfLine] c • f)
    (hb : b =ᵐ[halfLine] c • g) : sliceEndpoint a b (c • z) := by
  unfold sliceEndpoint at *
  filter_upwards [ha,h,ae_restrict_mem (μ := volume) measurableSet_Ioi] with t he hf ht
  have sub : Ioc 0 t ⊆ Ioi (0:ℝ) := fun _ hx => hx.1
  rw [he,Pi.smul_apply,hf,smul_add]
  simp only [intervalIntegral.integral_of_le (le_of_lt ht)]
  erw [integral_congr_ae (hb.filter_mono (ae_mono (Measure.restrict_mono sub le_rfl)))]
  simp only [Pi.smul_apply, integral_smul]

private lemma good_scale (R : System n) (c : ℂ) {u : H2 n} {a b : ySpace n}
    (h : R.good u a b) : R.good (scaleGraph c u) (c • a) (c • b) := by
  have hs (x : L2 n) : ∀ᵐ η, R.S.A (c • x) η =ᵐ[halfLine] c • R.S.A x η := by
    rw [R.eq,R.eq,Poisson.smul]
    exact Measure.ae_ae_of_ae_prod (Lp.coeFn_smul c (R.A x))
  unfold good
  rw [map_smul,map_smul]
  filter_upwards [h,hs (U u),hs (V u),hs (W u),Lp.coeFn_smul c (R.S.T a),
    Lp.coeFn_smul c (R.S.T b)] with η hu hx hy hz ha hb
  rw [ha,hb,Pi.smul_apply,Pi.smul_apply,← smul_neg]
  exact ⟨endpoint_scale c hu.1 hx hy,endpoint_scale c hu.2 hy hz⟩

private lemma trace_small {Y : Transform n} (hp : normalized Y)
    {j : ℕ} {a : ySpace n} {r : ℝ} (h : traceBound j (Y a) r) :
    ‖a‖^2 ≤ 2 * r := by
  have he : ‖Y a‖^2 ≤ 2 * ((2 * Real.pi)^n * r) := by
    rw [← lp_square]
    refine le_trans (integral_mono ((Lp.memLp _).norm.integrable_sq) h.1 ?_) h.2
    intro η
    exact le_mul_of_one_le_left (sq_nonneg _) (one_le_pow₀ (k_one η))
  rw [hp,mul_left_comm] at he
  exact le_of_mul_le_mul_left he (by positivity)

private lemma same_trace (a b : H2 n → ySpace n)
    (ha : ∀ u v, ‖a u - a v‖^2 ≤ 2 * graphDistSq2 u v)
    (hb : ∀ u v, ‖b u - b v‖^2 ≤ 2 * graphDistSq2 u v)
    (he : ∀ v f, compactSmoothUpTo f → representsH2 v f → a v = b v)
    (u : H2 n) : a u = b u := by
  by_contra h
  have hp := norm_sub_pos_iff.mpr h
  obtain ⟨v,f,hf,hv,hd⟩ := densityH2 u (‖a u - b u‖ / 4) (by positivity)
  have ht' := norm_add_le (a u - a v) (b v - b u)
  rw [show a u - a v + (b v - b u) = a u - b u by
    rw [he v f hf hv,sub_add_sub_cancel], norm_sub_rev (b v)] at ht'
  nlinarith [ha u v,hb u v,sq_nonneg (‖a u - a v‖ - ‖b u - b v‖),
    pow_le_pow_left₀ hp.le ht' 2]

private lemma compatible {Y : Transform n} {d b : H2 n → ySpace n}
    (hp : normalized Y) (ht : traces Y d b) (R : System n) :
    ∀ u, R.good u (d u) (b u) := by
  choose a e hg using R.exists_good
  have hb (u v) := R.bounds (R.good_sub (hg u) (hg v))
  simp only [sub_norm] at hb
  intro u
  have hd := same_trace d a (fun x y => trace_small hp ((ht x).2.2.2 y).1)
    (fun x y => trace_small R.hp (hb x y).1)
    (fun v f hf hv => Lp.ext (((ht v).1 f hf hv).1.trans
      (R.agree (hg v) f hf hv).1.symm)) u
  have hn := same_trace b e (fun x y => trace_small hp ((ht x).2.2.2 y).2)
    (fun x y => trace_small R.hp (hb x y).2)
    (fun v f hf hv => Lp.ext (((ht v).1 f hf hv).2.trans
      (R.agree (hg v) f hf hv).2.symm)) u
  rw [hd,hn]
  exact hg u

private lemma bound_L (u : H2 n) :
    ‖weakL u‖^2 ≤ (1 + ((n+1 : ℕ) : ℝ))^2 * h2Norm u^2 := by
  have h0 : ‖U u‖ ≤ h2Norm u := by
    refine le_of_sq_le_sq ?_ (show 0 ≤ h2Norm u from Real.sqrt_nonneg _)
    rw [h2Norm,Real.sq_sqrt (by positivity),h1Norm,Real.sq_sqrt (by positivity)]
    unfold U
    exact le_trans (le_add_of_nonneg_right (by positivity)) (le_add_of_nonneg_right (by positivity))
  have hi (i : Fin (n+1)) : ‖u.val.2 i i‖ ≤ h2Norm u := by
    refine le_of_sq_le_sq ?_ (show 0 ≤ h2Norm u from Real.sqrt_nonneg _)
    rw [h2Norm,Real.sq_sqrt (by positivity)]
    refine le_trans ?_ (le_add_of_nonneg_left (sq_nonneg _))
    exact le_trans (Finset.single_le_sum (f := fun j => ‖u.val.2 i j‖^2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ i))
      (Finset.single_le_sum (f := fun k => ∑ j, ‖u.val.2 k j‖^2) (fun _ _ => by positivity) (Finset.mem_univ i))
  rw [← mul_pow]
  apply pow_le_pow_left₀ (norm_nonneg _)
  refine (norm_sub_le _ _).trans (add_le_add h0 ((norm_sum_le _ _).trans
    (Finset.sum_le_sum fun i _ => hi i)) |>.trans ?_)
  simp [add_mul]

private lemma iso_of_solves {Y : Transform n} {A : L2 n → E n → ℝ → ℂ}
    {q : L2 n → H2 n} {K : DirichletData Y → H2 n}
    {j : ℕ} {B : H2 n → ySpace n} {m : E n → ℂ} {J : E n → ℝ → ℝ → ℂ}
    (hs : solves Y A q K j B m J) {C : ℝ}
    (hb : ∀ u, mass j (Y (B u)) ≤ C * h2Norm u^2)
    (hd : ∀ u v, B (subGraph u v) = B u - B v)
    (hc : ∀ c u, B (scaleGraph c u) = c • B u)
    (hz : ∀ u, weakL u = 0 → B u = 0 → U u = 0) :
    boundaryIso Y j B := by
  obtain ⟨M,h,D,S,_,hr⟩ := hs
  refine ⟨⟨h,?_,?_⟩,⟨(1 + ((n+1 : ℕ) : ℝ))^2 + C,?_⟩,
    fun u v => ⟨subGraph u v,rfl,weakL_sub u v,hd u v⟩,
    fun c u => ⟨scaleGraph c u,rfl,?_,hc c u⟩⟩
  · intro u v e
    have e₁ : weakL u = weakL v := congrArg Prod.fst e
    have e₂ : B u = B v := congrArg (fun p : L2 n × Data Y j => p.2.val) e
    exact graph_ext (sub_eq_zero.mp (hz (subGraph u v)
      (by rw [weakL_sub,e₁,sub_self]) (by rw [hd,e₂,sub_self])))
  · rintro ⟨f,g⟩
    have eq := ((hr f).2 g).2
    exact ⟨S f g,Prod.ext eq.1 (Subtype.ext eq.2.1)⟩
  · intro u
    rw [add_mul]
    exact add_le_add (bound_L u) (hb u)
  · simp only [weakL,scaleGraph,U,smul_sub,Finset.smul_sum]

theorem boundaryInverses : Expected.boundaryInverses := by
  intro n
  obtain ⟨Y,A,T,q,d,b,K,hy,hp,ht,hq,tr,hk,he,hD,hR⟩ := correction n
  obtain ⟨R⟩ := system_exists n
  have hg := compatible hp tr R
  have hs (u v) := good_unique (hg (subGraph u v)) (R.good_sub (hg u) (hg v))
  have hc (c u) := good_unique (hg (scaleGraph c u)) (good_scale R c (hg u))
  have hz (u : H2 n) (hu : weakL u = 0) :=
    (halfUniqueness R.S.T R.S.agrees R.hp u (d u) (b u) _ _ _ hu
      (R.S.slices u.val.1) (R.S.represents _) ((R.weak2 u).and (hg u))).2
  refine ⟨Y,A,T,q,d,b,K,hy,hp,ht,hq,tr,hk,he,?_,hD,fun β hβ => ⟨?_,hR β hβ⟩⟩
  · refine iso_of_solves hD (C := 2 * (2 * Real.pi)^n) ?_
      (fun u v => (hs u v).1) (fun c u => (hc c u).1) (fun u hu => (hz u hu).1)
    intro u
    rw [mul_assoc]
    exact (tr u).2.1.2
  · refine iso_of_solves (hR β hβ)
      (fun u => (robin_bound (tr u).2.1 (tr u).2.2.1 β).2) ?_ ?_
      (fun u hu => (hz u hu).2 β hβ)
    · intro u v
      rw [(hs u v).1,(hs u v).2,smul_sub]
      abel
    · intro c u
      rw [(hc c u).1,(hc c u).2,smul_add,smul_comm (β : ℂ) c]

end JointExpansions.AN19.Flat.Green
