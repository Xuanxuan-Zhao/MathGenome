import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.MatchingPhase
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Module
noncomputable section
open scoped ContDiff
open Module Filter Topology
namespace JointExpansions.AN19.Matching
variable {x y w n k : ℕ}

theorem normalization : Expected.normalization := by
  intro x y w n k m₁ m₂
  constructor
  · unfold phaseOrder
    push_cast
    ring
  · unfold phaseFactor
    rw [← Complex.ofReal_mul, ← Real.rpow_add (by positivity : 0 < 2 * Real.pi)]
    push_cast
    congr 2; ring

theorem change : Expected.change := by
  intro n k y b u hu
  have d := ((hasFDerivAt_id (𝕜 := ℝ) u.2.2).const_smul (radius u)⁻¹).const_add b
  refine ⟨?_, ?_, ?_⟩
  · change (u.1,u.2.1,b + (radius u)⁻¹ • radius u • (u.2.2 - b)) = u
    simp [inv_smul_smul₀ hu.ne']
  · change (u.1,u.2.1,radius u • (b + (radius u)⁻¹ • u.2.2 - b)) = u
    simp [smul_inv_smul₀ hu.ne']
  · rw [show fderiv ℝ (fun v : E y => b + (radius u)⁻¹ • v) u.2.2 = _ from d.fderiv]
    change |LinearMap.det ((radius u)⁻¹ • (1 : E y →ₗ[ℝ] E y))| = _
    rw [LinearMap.det_smul, map_one, mul_one, inv_pow, abs_of_pos (by positivity)]
    simp [E]

variable (L : Coordinates n k y) (b : E y)
private def unpack (t : E (n+k+y)) := decode b (L t)

private lemma radpos {u : Block n k y} (hu : u.1 ≠ 0) : 0 < radius u := by
  unfold radius
  positivity

private lemma radSmooth {u : Block n k y} (hu : u.1 ≠ 0) :
    ContDiffAt ℝ ∞ radius u := by
  exact (((contDiffAt_fst).norm_sq ℝ).add
    (contDiffAt_snd.fst.norm_sq ℝ)).sqrt (by dsimp; positivity)

private lemma unpackSmooth {t} (ht : (L t).1 ≠ 0) :
    ContDiffAt ℝ ∞ (unpack L b) t := by
  have h := ((radSmooth ht).inv (radpos ht).ne').comp t L.contDiff.contDiffAt
  unfold unpack decode
  exact L.contDiff.contDiffAt.fst.prodMk (L.contDiff.contDiffAt.snd.fst.prodMk
    (contDiffAt_const.add (h.smul L.contDiff.contDiffAt.snd.snd)))

private lemma unpackOnto {t} (ht : (L t).1 ≠ 0) :
    Function.Surjective (fderiv ℝ (unpack L b) t) := by
  let R := fun u => L.symm (encode b u)
  let u := unpack L b t
  have hu : u.1 ≠ 0 := ht
  have dr : ContDiffAt ℝ ∞ R u :=
    L.symm.contDiff.contDiffAt.comp u (contDiffAt_fst.prodMk
      (contDiffAt_snd.fst.prodMk ((radSmooth hu).smul (contDiffAt_snd.snd.sub contDiffAt_const))))
  have he : R u = t := by
    unfold R u unpack
    rw [(change b (L t) (radpos ht)).2.1, L.symm_apply_apply]
  have hi : unpack L b ∘ R =ᶠ[𝓝 u] id := by
    filter_upwards [(continuous_fst.continuousAt.eventually_ne hu)] with p hp
    simp only [Function.comp_apply, R, unpack, L.apply_symm_apply, id_eq]
    exact (change b p (radpos hp)).1
  have dd := fderiv_comp u (f := R) (g := unpack L b)
    (by rw [he]; exact (unpackSmooth L b ht).differentiableAt (by simp))
    (dr.differentiableAt (by simp))
  rw [hi.fderiv_eq, fderiv_id, he] at dd
  exact fun z => ⟨fderiv ℝ R u z, DFunLike.congr_fun dd.symm z⟩

private lemma decode_scale (u : Block n k y) {r : ℝ} (hr : 0 < r) :
    (decode b (r • u)).2.2 = (decode b u).2.2 := by
  have h : radius (r • u) = r * radius u := by
    simp only [radius, Prod.smul_fst, Prod.smul_snd, norm_smul, Real.norm_eq_abs,
      abs_of_pos hr, mul_pow, ← mul_add, Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq hr.le]
  change b + (radius (r • u))⁻¹ • r • u.2.2 = _
  rw [h, mul_inv_rev, mul_smul, inv_smul_smul₀ hr.ne']
  rfl

variable {L : Coordinates n k y} {b : E y}
  {f : Leg x y n → ℝ} {g : Leg y w k → ℝ} {S : Set (Point x w n k y)}
private structure Data (L : Coordinates n k y) (b : E y)
    (f : Leg x y n → ℝ) (g : Leg y w k → ℝ)
    (S : Set (Point x w n k y)) : Prop where
  op : IsOpen S
  nz : ∀ q ∈ S, (L q.2).1 ≠ 0
  df : ∀ q ∈ S, ContDiffAt ℝ ∞ f (left L b q)
  dg : ∀ q ∈ S, ContDiffAt ℝ ∞ g (right L b q)

private def dl : Block n k y →L[ℝ] Leg x y n :=
  (ContinuousLinearMap.prod 0 ((ContinuousLinearMap.snd ℝ (E k) (E y)).comp
    (ContinuousLinearMap.snd ℝ (E n) _))).prod (ContinuousLinearMap.fst ℝ _ _)
private def dr : Block n k y →L[ℝ] Leg y w k :=
  (ContinuousLinearMap.prod ((ContinuousLinearMap.snd ℝ (E k) (E y)).comp
    (ContinuousLinearMap.snd ℝ (E n) _)) 0).prod
      ((ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _))

private def H (L : Coordinates n k y) (b : E y) (f : Leg x y n → ℝ) (g : Leg y w k → ℝ)
    (q : Point x w n k y) : Block n k y →L[ℝ] ℝ :=
  (fderiv ℝ f (left L b q)).comp dl + (fderiv ℝ g (right L b q)).comp dr

private def J (L : Coordinates n k y) (b : E y) (q : Point x w n k y) :=
  fderiv ℝ (unpack L b) q.2

variable (D : Data L b f g S) {q : Point x w n k y}
include D
private lemma legSmooth (hq : q ∈ S) :
    ContDiffAt ℝ ∞ (left L b : Point x w n k y → _) q ∧
    ContDiffAt ℝ ∞ (right L b : Point x w n k y → _) q := by
  have d := (unpackSmooth L b (D.nz q hq)).comp q contDiffAt_snd
  exact ⟨(contDiffAt_fst.fst.prodMk d.snd.snd).prodMk d.fst,
    (d.snd.snd.prodMk contDiffAt_fst.snd).prodMk d.snd.fst⟩

private lemma diffH (hq : q ∈ S) : DifferentiableAt ℝ (H L b f g) q := by
  obtain ⟨l,r⟩ := legSmooth D hq
  have a := ((D.df q hq).fderiv_right (m := ∞) (by simp)).comp q l
  have c := ((D.dg q hq).fderiv_right (m := ∞) (by simp)).comp q r
  exact ((a.clm_comp (contDiffAt_const (c := (dl : Block n k y →L[ℝ] Leg x y n)))).add
    (c.clm_comp (contDiffAt_const (c := (dr : Block n k y →L[ℝ] Leg y w k))))).differentiableAt (by simp)

private lemma freq (hq : q ∈ S) (h : E (n+k+y)) :
    fderiv ℝ (combined L b f g) q (0,h) = H L b f g q (J L b q h) := by
  have u := ((unpackSmooth L b (D.nz q hq)).differentiableAt (by simp)).hasFDerivAt.comp q
    (hasFDerivAt_id (𝕜 := ℝ) q).snd
  have i := (hasFDerivAt_id (𝕜 := ℝ) q).fst
  have a := ((D.df q hq).differentiableAt (by simp)).hasFDerivAt.comp q
    ((i.fst.prodMk u.snd.snd).prodMk u.fst)
  have c := ((D.dg q hq).differentiableAt (by simp)).hasFDerivAt.comp q
    ((u.snd.snd.prodMk i.snd).prodMk u.snd.fst)
  exact DFunLike.congr_fun (a.add c).fderiv (0,h)

private lemma lift (hq : q ∈ S) :
    phaseLift (combined L b f g) q = outer L b f g q := by
  have i := hasFDerivAt_id (𝕜 := ℝ) q.1
  have a := ((D.df q hq).differentiableAt (by simp)).hasFDerivAt.comp q.1
    (((i.fst.prodMk (hasFDerivAt_const (left L b q).1.2 q.1))).prodMk
      (hasFDerivAt_const (left L b q).2 q.1))
  have c := ((D.dg q hq).differentiableAt (by simp)).hasFDerivAt.comp q.1
    (((hasFDerivAt_const (right L b q).1.1 q.1).prodMk i.snd).prodMk
      (hasFDerivAt_const (right L b q).2 q.1))
  have p := ((D.df q hq).differentiableAt (by simp)).hasFDerivAt.comp (left L b q).1
    ((hasFDerivAt_id (𝕜 := ℝ) (left L b q).1).prodMk
      (hasFDerivAt_const (left L b q).2 (left L b q).1))
  have s := ((D.dg q hq).differentiableAt (by simp)).hasFDerivAt.comp (right L b q).1
    ((hasFDerivAt_id (𝕜 := ℝ) (right L b q).1).prodMk
      (hasFDerivAt_const (right L b q).2 (right L b q).1))
  refine Prod.ext rfl ?_
  simp only [Function.comp_def, id_eq] at p s
  exact (a.add c).fderiv.trans (by
    unfold outer phaseLift
    dsimp only
    rw [p.fderiv,s.fderiv]
    rfl)

omit D in
private lemma basisZero {m : ℕ} (a : E m →L[ℝ] ℝ)
    (ha : ∀ j, a (EuclideanSpace.single j 1) = 0) (v : E m) : a v = 0 := by
  have he : ∑ j, v j • (EuclideanSpace.single j (1 : ℝ) : E m) = v := by
    simpa only [EuclideanSpace.basisFun_apply, EuclideanSpace.basisFun_repr] using
      (EuclideanSpace.basisFun (Fin m) ℝ).sum_repr v
  rw [← he, map_sum]
  simp [ha]

private lemma crit :
    criticalSet S (combined L b f g) = matchingSet L b f g S := by
  ext q
  refine and_congr_right fun hq => ?_
  constructor
  · intro h v
    obtain ⟨t,rfl⟩ := unpackOnto L b (D.nz q hq) v
    exact basisZero ((H L b f g q).comp (J L b q))
      (fun j => (freq D hq _).symm.trans (h j)) t
  · intro h j
    exact (freq D hq _).trans (h _)

private lemma tangent (hq : q ∈ matchingSet L b f g S) (z : Point x w n k y) :
    z ∈ LinearMap.ker (phaseThetaDifferential (combined L b f g) q) ↔
      ∀ h, fderiv ℝ (fun p => equations L b f g p h) q z = 0 := by
  have zero : H L b f g q = 0 := ContinuousLinearMap.ext hq.2
  have d := (diffH D hq.1).hasFDerivAt
  have j : DifferentiableAt ℝ (J L b : Point x w n k y → _) q :=
    (((unpackSmooth L b (D.nz q hq.1)).fderiv_right (m := ∞) (by simp)).comp q
      contDiffAt_snd).differentiableAt (by simp)
  let F := H L b f g
  let K : Point x w n k y → _ := J L b
  let a := (fderiv ℝ F q z).comp (K q)
  have eq (h : Block n k y) :
      fderiv ℝ (fun p => equations L b f g p h) q z = fderiv ℝ F q z h := by
    exact (DFunLike.congr_fun (d.clm_apply (hasFDerivAt_const h q)).fderiv z).trans
      (by simp [F])
  have deriv (t : E (n+k+y)) :
      HasFDerivAt (fun p => F p (K p t)) ((fderiv ℝ F q).flip (K q t)) q := by
    have dd := d.clm_apply (j.hasFDerivAt.clm_apply (hasFDerivAt_const t q))
    rw [zero, ContinuousLinearMap.zero_comp, zero_add] at dd
    exact dd
  let s := fun i : Fin (n+k+y) => (EuclideanSpace.single i (1 : ℝ) : E (n+k+y))
  have dp : HasFDerivAt (fun p i => phasePartial (combined L b f g) i p)
      (ContinuousLinearMap.pi (fun i => (fderiv ℝ F q).flip (K q (s i)))) q := by
    apply hasFDerivAt_pi.mpr
    intro i
    apply (deriv (s i)).congr_of_eventuallyEq
    filter_upwards [D.op.mem_nhds hq.1] with p hp
    exact freq D hp _
  rw [LinearMap.mem_ker, phaseThetaDifferential, dp.fderiv]
  simp_rw [eq]
  constructor
  · intro h v
    obtain ⟨t,rfl⟩ := unpackOnto L b (D.nz q hq.1) v
    exact basisZero a (fun i => congrFun h i) t
  · intro h
    exact funext fun i => h (K q (s i))

omit D
theorem geometry : Expected.geometry := by
  intro x y w n k L b f g A B S e Λ hf hg hs hleg hm
  have D : Data L b f g S :=
    ⟨hs.1, fun q h => (hf.1.1.2 _ (hleg q h).1).1,
      fun q h => hf.1.2.1.contDiffAt (hf.1.1.1.mem_nhds (hleg q h).1),
      fun q h => hg.1.2.1.contDiffAt (hg.1.1.1.mem_nhds (hleg q h).2)⟩
  have ph : IsPhase S (combined L b f g) := by
    refine ⟨hs, fun q h => ?_, fun q h r hr => ?_⟩
    · obtain ⟨l,t⟩ := legSmooth D h
      exact (((D.df q h).comp q l).add ((D.dg q h).comp q t)).contDiffWithinAt
    · have l := hf.1.2.2 _ (hleg q h).1 r hr
      have t := hg.1.2.2 _ (hleg q h).2 r hr
      unfold combined left right
      simp only [map_smul, decode_scale b _ hr, Prod.smul_fst, Prod.smul_snd, mul_add]
      exact congrArg₂ (· + ·) l t
  obtain ⟨im,lag,empty,tan⟩ := hm
  have pt (q) (hq : q ∈ matchingSet L b f g S) :
      let T := LinearMap.ker (phaseThetaDifferential (combined L b f g) q)
      finrank ℝ T = finrank ℝ (E x × E w) + e ∧
      EmbeddedPatchAt (matchingSet L b f g S) q (finrank ℝ (E x × E w) + e) T ∧
      let P := (fderiv ℝ (phaseLift (combined L b f g)) q).toLinearMap.comp T.subtype
      EmbeddedPatchAt Λ (phaseLift (combined L b f g) q) (finrank ℝ (E x × E w))
        (LinearMap.range P) ∧ finrank ℝ (LinearMap.ker P) = e := by
    obtain ⟨T,ht,hT⟩ := tan q hq
    have he : LinearMap.ker (phaseThetaDifferential (combined L b f g) q) = T :=
      Submodule.ext fun z => (tangent D hq z).trans (ht z).symm
    have ev : phaseLift (combined L b f g) =ᶠ[𝓝 q] outer L b f g := by
      filter_upwards [D.op.mem_nhds hq.1] with p hp
      exact lift D hp
    rw [he, ev.fderiv_eq, ev.eq_of_nhds]
    exact hT
  have rank (q) (hq : q ∈ matchingSet L b f g S) :
      finrank ℝ (LinearMap.range (phaseThetaDifferential (combined L b f g) q)) + e =
        n+k+y := by
    have h := (phaseThetaDifferential (combined L b f g) q).finrank_range_add_finrank_ker
    rw [(pt q hq).1, Module.finrank_prod, Module.finrank_prod, Module.finrank_prod] at h
    simp only [E, finrank_euclideanSpace_fin] at h
    omega
  refine ⟨crit D, ?_⟩
  unfold IsCleanPhase
  rw [crit D]
  refine ⟨ph, ?_, ?_, lag, fun q hq => ⟨?_, (pt q hq).2⟩⟩
  · rcases (matchingSet L b f g S).eq_empty_or_nonempty with h|⟨q,h⟩
    · exact empty h
    · have := rank q h
      omega
  · exact (Set.EqOn.image_eq (fun q h => lift D h.1)).trans im
  · exact Nat.eq_sub_of_add_eq (rank q hq)


section Product
variable {U : Set (E x × E y)} {V : Set (E y × E w)}
  {ψ : Point x w n k y → ℂ} {χ : E (n+k+y) → ℂ}
  {a : Leg x y n → ℂ} {c : Leg y w k → ℂ}

structure Patch (L : Coordinates n k y) (b : E y)
    (U : Set (E x × E y)) (V : Set (E y × E w))
    (S : Set (Point x w n k y)) (ψ : Point x w n k y → ℂ) : Prop where
  ou : IsOpen U
  ov : IsOpen V
  cone : PhaseCone S
  legs : ∀ q ∈ S, (left L b q).1 ∈ U ∧ (right L b q).1 ∈ V ∧
      (L q.2).1 ≠ 0 ∧ (L q.2).2.1 ≠ 0
  loc : angularLocalization S ψ
  sm : ContDiffOn ℝ ∞ ψ {q | q.2 ≠ 0}
  hom : ∀ q ∈ S, ∀ r : ℝ, 0 < r → ψ (q.1,r • q.2) = ψ q

def term (L : Coordinates n k y) (b : E y) (ψ : Point x w n k y → ℂ)
    (a : Leg x y n → ℂ) (c : Leg y w k → ℂ) (q : Point x w n k y) :=
  ψ q * ((radius (L q.2) ^ y)⁻¹ : ℝ) * a (left L b q) * c (right L b q)

variable (P : Patch L b U V S ψ)
include P
lemma Patch.support (hq : q ∈ tsupport ψ) (hn : q.2 ≠ 0) : q ∈ S := by
  obtain ⟨K,_,hs,h⟩ := P.loc
  have t := (P.cone.2 _ (hs (h q hq hn))).2 ‖q.2‖ (norm_pos_iff.mpr hn)
  simpa [smul_inv_smul₀ (norm_ne_zero_iff.mpr hn)] using t

lemma Patch.termSmooth
    (ha : ContDiffOn ℝ ∞ a (U ×ˢ {t | t ≠ 0}))
    (hc : ContDiffOn ℝ ∞ c (V ×ˢ {t | t ≠ 0}))
    (hn : q.2 ≠ 0) : ContDiffAt ℝ ∞ (term L b ψ a c) q := by
  by_cases h : q ∈ tsupport ψ
  · obtain ⟨u,v,h₁,h₂⟩ := P.legs q (P.support h hn)
    have d := (unpackSmooth L b h₁).comp q contDiffAt_snd
    have l : ContDiffAt ℝ ∞ (left L b : Point x w n k y → _) q :=
      (contDiffAt_fst.fst.prodMk d.snd.snd).prodMk d.fst
    have r : ContDiffAt ℝ ∞ (right L b : Point x w n k y → _) q :=
      (d.snd.snd.prodMk contDiffAt_fst.snd).prodMk d.snd.fst
    have da := (ha.contDiffAt ((P.ou.prod (isOpen_ne_fun continuous_id continuous_const)).mem_nhds
      (show left L b q ∈ U ×ˢ {t | t ≠ 0} from ⟨u,h₁⟩))).comp q l
    have dc := (hc.contDiffAt ((P.ov.prod (isOpen_ne_fun continuous_id continuous_const)).mem_nhds
      (show right L b q ∈ V ×ˢ {t | t ≠ 0} from ⟨v,h₂⟩))).comp q r
    have dp := P.sm.contDiffAt ((isOpen_ne_fun continuous_snd continuous_const).mem_nhds
      (show q ∈ {p : Point x w n k y | p.2 ≠ 0} from hn))
    have dj := (((radSmooth h₁).pow y).inv (pow_ne_zero _ (radpos h₁).ne')).comp q
      (L.contDiff.contDiffAt.comp q contDiffAt_snd)
    exact ((dp.mul (Complex.ofRealCLM.contDiff.contDiffAt.comp q dj)).mul da).mul dc
  · apply (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp h] with p hp
    simp [term, show ψ p = 0 from hp]

lemma Patch.termHom {s t : ℝ}
    (ha : ∀ x ∈ U, ∀ z : E n, z ≠ 0 → ∀ r : ℝ, 0 < r →
      a (x,r • z) = (r ^ s : ℝ) • a (x,z))
    (hc : ∀ x ∈ V, ∀ z : E k, z ≠ 0 → ∀ r : ℝ, 0 < r →
      c (x,r • z) = (r ^ t : ℝ) • c (x,z))
    (hn : q.2 ≠ 0) {r : ℝ} (hr : 0 < r) :
    term L b ψ a c (q.1,r • q.2) =
      (r ^ (s+t-y) : ℝ) • term L b ψ a c q := by
  by_cases h : q ∈ S
  · obtain ⟨u,v,h₁,h₂⟩ := P.legs q h
    have l : left L b (q.1,r • q.2) = ((left L b q).1,r • (left L b q).2) := by
      simp only [left,map_smul,decode_scale b _ hr,Prod.smul_fst]
    have d : right L b (q.1,r • q.2) = ((right L b q).1,r • (right L b q).2) := by
      simp only [right,map_smul,decode_scale b _ hr,Prod.smul_fst,Prod.smul_snd]
    have e : radius (L (r • q.2)) = r * radius (L q.2) := by
      simp only [map_smul,radius, Prod.smul_fst, Prod.smul_snd, norm_smul, Real.norm_eq_abs,
        abs_of_pos hr, mul_pow, ← mul_add, Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq hr.le]
    unfold term
    rw [P.hom q h r hr,l,d,ha _ u (left L b q).2 h₁ r hr,hc _ v (right L b q).2 h₂ r hr]
    simp only [e, mul_pow, Real.rpow_sub hr, Real.rpow_add hr, Real.rpow_natCast,
      Complex.real_smul, Complex.ofReal_mul, Complex.ofReal_inv,
      div_eq_mul_inv, mul_inv_rev]
    ring
  · have h₀ : ψ q = 0 := image_eq_zero_of_notMem_tsupport fun hp => h (P.support hp hn)
    have h₁ : ψ (q.1,r • q.2) = 0 := by
      apply image_eq_zero_of_notMem_tsupport
      intro hp
      have hh := (P.cone.2 _ (P.support hp (smul_ne_zero hr.ne' hn))).2 r⁻¹ (inv_pos.mpr hr)
      exact h (by simpa [inv_smul_smul₀ hr.ne'] using hh)
    simp [term,h₀,h₁]

def coefficient (L : Coordinates n k y) (b : E y) (ψ : Point x w n k y → ℂ)
    (a : ℕ → Leg x y n → ℂ) (c : ℕ → Leg y w k → ℂ) (j : ℕ)
    (q : Point x w n k y) :=
  ∑ i ∈ Finset.antidiagonal j, term L b ψ (a i.1) (c i.2) q

lemma Patch.coefficients {s t : ℝ} {A : ℕ → Leg x y n → ℂ} {C : ℕ → Leg y w k → ℂ}
    (ha : ∀ j, ContDiffOn ℝ ∞ (A j) (U ×ˢ {t | t ≠ 0}) ∧
      ∀ x ∈ U, ∀ z : E n, z ≠ 0 → ∀ r : ℝ, 0 < r →
        A j (x,r • z) = (r ^ (s-j) : ℝ) • A j (x,z))
    (hc : ∀ j, ContDiffOn ℝ ∞ (C j) (V ×ˢ {t | t ≠ 0}) ∧
      ∀ x ∈ V, ∀ z : E k, z ≠ 0 → ∀ r : ℝ, 0 < r →
        C j (x,r • z) = (r ^ (t-j) : ℝ) • C j (x,z)) (j : ℕ) :
    ContDiffOn ℝ ∞ (coefficient L b ψ A C j) (Set.univ ×ˢ {t | t ≠ 0}) ∧
      ∀ z ∈ (Set.univ : Set (E x × E w)), ∀ u : E (n+k+y), u ≠ 0 → ∀ r : ℝ, 0 < r →
        coefficient L b ψ A C j (z,r • u) =
          (r ^ (s+t-y-j) : ℝ) • coefficient L b ψ A C j (z,u) := by
  constructor
  · intro p hp
    apply ContDiffAt.contDiffWithinAt
    unfold coefficient
    apply ContDiffAt.sum
    intro i _
    exact P.termSmooth (ha i.1).1 (hc i.2).1 hp.2
  · intro z _ u hu r hr
    unfold coefficient
    rw [Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    have ij : i.1 + i.2 = j := Finset.mem_antidiagonal.mp hi
    rw [show s+t-y-j = (s-i.1)+(t-i.2)-y by rw [← ij]; push_cast; ring]
    exact P.termHom (q := (z,u)) (ha i.1).2 (hc i.2).2 hu hr

lemma Patch.cutSmooth (hχ : SymbolCutoff χ)
    (ha : ContDiffOn ℝ ∞ a (U ×ˢ Set.univ))
    (hc : ContDiffOn ℝ ∞ c (V ×ˢ Set.univ)) :
    ContDiff ℝ ∞ (fun p => χ p.2 * term L b ψ a c p) := by
  rw [contDiff_iff_contDiffAt]
  intro p
  by_cases h : p.2 = 0
  · apply (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq
    have ev : ∀ᶠ z in 𝓝 p.2, χ z = 0 := h.symm ▸ hχ.2.1
    filter_upwards [continuousAt_snd.eventually ev] with z hz
    simp [hz]
  · exact (hχ.1.contDiffAt.comp p contDiffAt_snd).mul
      (P.termSmooth (ha.mono (Set.prod_mono (Set.Subset.refl _) (Set.subset_univ _)))
        (hc.mono (Set.prod_mono (Set.Subset.refl _) (Set.subset_univ _))) h)
end Product

section Scaled
variable {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z] {N : ℕ}
  {a : Z × E N → ℂ} {m : ℝ}

def dilate (r : ℝ) : Z × E N →L[ℝ] Z × E N :=
  (ContinuousLinearMap.fst ℝ _ _).prod (r • ContinuousLinearMap.snd ℝ _ _)

lemma rescalePartials (ha : ContDiff ℝ ∞ a) (r : ℝ) (v : List Z) (w : List (E N)) :
    partials (v.map (fun x => (x, 0)) ++ w.map (fun t => (0, t))) (a ∘ dilate r) =
    fun p => (r ^ w.length) •
      partials (v.map (fun x => (x, 0)) ++ w.map (fun t => (0, t))) a (dilate r p) := by
  have sm (ds : List (Z × E N)) : ContDiff ℝ ∞ (partials ds a) := by
    induction ds with
    | nil => exact ha
    | cons z ds ih => exact (ih.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  have h (ds : List (Z × E N)) (c : ℝ) (p z : Z × E N) :
      fderiv ℝ (fun q => c • partials ds a (dilate r q)) p z =
        c • fderiv ℝ (partials ds a) (dilate r p) (dilate r z) :=
    DFunLike.congr_fun (((((sm ds).differentiable (by simp)) (dilate r p)).hasFDerivAt.comp p
      ((dilate r : Z × E N →L[ℝ] Z × E N)).hasFDerivAt).const_smul c).fderiv z
  induction v with
  | nil =>
    simp only [List.map_nil, List.nil_append]
    induction w with
    | nil => simp [partials, Function.comp_def]
    | cons t w ih =>
      funext p
      simp only [List.map_cons, List.length_cons]
      change fderiv ℝ (partials _ (a ∘ dilate r)) p (0,t) = _ • fderiv ℝ (partials _ a) _ (0,t)
      rw [ih,h]
      rw [show dilate r ((0 : Z),t) = r • ((0 : Z),t) by simp [dilate, Prod.smul_mk], map_smul, pow_succ, mul_smul]
  | cons x v ih =>
    funext p
    simp only [List.map_cons,List.cons_append]
    change fderiv ℝ (partials _ (a ∘ dilate r)) p (x,0) = _ • fderiv ℝ (partials _ a) _ (x,0)
    rw [ih,h]
    simp [dilate]

def ScaledBounds (m : ℝ) (a : Z × E N → ℂ) : Prop :=
  ∀ (v : List Z) (w : List (E N)), ∃ C R : ℝ, 0 ≤ C ∧
    ∀ q ∈ tsupport a, R < ‖q.2‖ →
      ‖partials (v.map (fun x => (x, 0)) ++ w.map (fun t => (0, t)))
        (a ∘ dilate (rho q.2)) (q.1, (rho q.2)⁻¹ • q.2)‖ ≤ C * rho q.2 ^ m

lemma ScaledBounds.symbol [FiniteDimensional ℝ Z] (h : ScaledBounds m a)
    (ha : ContDiff ℝ ∞ a) : phaseSymbol Set.univ m a := by
  refine ⟨ha.contDiffOn, ?_⟩
  intro K _ hK v w
  obtain ⟨C,R,hC,bd⟩ := h v w
  let ds := v.map (fun x => (x, (0 : E N))) ++ w.map (fun t => ((0 : Z), t))
  let s := m - w.length
  have pos (t : E N) : 0 < rho t := by unfold rho; positivity
  have sm (l : List (Z × E N)) : ContDiff ℝ ∞ (partials l a) := by
    induction l with
    | nil => exact ha
    | cons z l ih => exact (ih.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  have wc : Continuous (fun p : Z × E N => rho p.2 ^ s) := by
    have c : Continuous (fun p : Z × E N => rho p.2) := by unfold rho; fun_prop
    exact c.rpow_const fun p => Or.inl (pos _).ne'
  obtain ⟨D,db⟩ := (hK.prod (isCompact_closedBall (0 : E N) R)).exists_bound_of_continuousOn
    (((sm ds).continuous.norm.div wc (fun p => (Real.rpow_pos_of_pos (pos _) s).ne')).continuousOn)
  refine ⟨max C D,hC.trans (le_max_left _ _),?_⟩
  intro q hq
  change ‖partials ds a q‖ ≤ max C D * rho q.2 ^ s
  have hp := Real.rpow_pos_of_pos (pos q.2) s
  by_cases hr : R < ‖q.2‖
  · apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_left C D) hp.le)
    by_cases ht : q ∈ tsupport a
    · have b := bd q ht hr
      rw [rescalePartials ha, norm_smul, Real.norm_eq_abs, abs_of_pos (pow_pos (pos _) _)] at b
      have e : dilate (rho q.2) (q.1,(rho q.2)⁻¹ • q.2) = q := by
        simp [dilate, smul_inv_smul₀ (pos q.2).ne']
      rw [e,mul_comm (rho q.2 ^ w.length)] at b
      unfold s
      rw [Real.rpow_sub (pos _),Real.rpow_natCast,← mul_div_assoc, le_div_iff₀ (pow_pos (pos _) _)]
      exact b
    · have vanish (l : List (Z × E N)) : partials l a =ᶠ[𝓝 q] fun _ => 0 := by
        induction l with
        | nil => exact notMem_tsupport_iff_eventuallyEq.mp ht
        | cons z l ih =>
          filter_upwards [ih.fderiv (𝕜 := ℝ)] with p he
          change fderiv ℝ (partials l a) p z = 0
          rw [he]
          simp
      rw [(vanish ds).eq_of_nhds, norm_zero]
      exact mul_nonneg hC hp.le
  · rw [← div_le_iff₀ hp]
    exact le_max_of_le_right ((le_abs_self _).trans (db q
      ⟨hq.1, by simpa [Metric.mem_closedBall] using le_of_not_gt hr⟩))

end Scaled

lemma classical_of_scaled {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [FiniteDimensional ℝ Z] {N : ℕ} {m : ℝ} {a : Z × E N → ℂ}
    {χ : E N → ℂ} {B : ℕ → Z × E N → ℂ}
    (ha : ContDiff ℝ ∞ a) (hχ : SymbolCutoff χ)
    (hB : ∀ j, ContDiffOn ℝ ∞ (B j) (Set.univ ×ˢ {t | t ≠ 0}) ∧
      ∀ z ∈ (Set.univ : Set Z), ∀ u : E N, u ≠ 0 → ∀ r : ℝ, 0 < r →
        B j (z,r • u) = (r ^ (m-j) : ℝ) • B j (z,u))
    (h : ∀ d : ℕ, ScaledBounds (m-d)
      (fun p => a p - ∑ j ∈ Finset.range d, χ p.2 * B j p)) :
    classicalPhaseAmplitude Set.univ m a := by
  refine ⟨ScaledBounds.symbol (by simpa using h 0) ha, χ, B, hχ, hB, ?_⟩
  intro d _
  apply (h d).symbol
  apply ha.sub
  rw [contDiff_iff_contDiffAt]
  intro p
  apply ContDiffAt.sum
  intro j _
  by_cases hp : p.2 = 0
  · apply (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq
    have ev : ∀ᶠ z in 𝓝 p.2, χ z = 0 := hp.symm ▸ hχ.2.1
    filter_upwards [continuousAt_snd.eventually ev] with z hz
    simp [hz]
  · exact (hχ.1.contDiffAt.comp p contDiffAt_snd).mul
      ((hB j).1.contDiffAt ((isOpen_univ.prod (isOpen_ne_fun continuous_id continuous_const)).mem_nhds
        (show p ∈ Set.univ ×ˢ {t | t ≠ 0} from ⟨trivial,hp⟩)))


section Jets
variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {K : Set X} {s t : ℝ} {F G : ℝ → X → ℂ}

def dir (v : X) (f : X → ℂ) (p : X) := fderiv ℝ f p v

def Jet (K : Set X) (s : ℝ) (F : ℝ → X → ℂ) : ℕ → Prop
  | 0 => (∀ r : ℝ, 1 ≤ r → ∀ p ∈ K, ContDiffAt ℝ ∞ (F r) p) ∧
      ∃ C : ℝ, 0 ≤ C ∧ ∀ r : ℝ, 1 ≤ r → ∀ p ∈ K, ‖F r p‖ ≤ C * r ^ s
  | d+1 => Jet K s F 0 ∧ ∀ v, Jet K s (fun r => dir v (F r)) d

variable {d : ℕ}
lemma Jet.base (h : Jet K s F d) : Jet K s F 0 := by
  cases d with
  | zero => exact h
  | succ d => rw [Jet] at h; exact h.1

lemma Jet.smooth (h : Jet K s F d) {r : ℝ} (hr : 1 ≤ r) {p} (hp : p ∈ K) :
    ContDiffAt ℝ ∞ (F r) p := by
  have a := h.base
  rw [Jet] at a
  exact a.1 r hr p hp

lemma Jet.congr (h : Jet K s F d)
    (e : ∀ r : ℝ, 1 ≤ r → ∀ p ∈ K, G r =ᶠ[𝓝 p] F r) : Jet K s G d := by
  induction d generalizing F G with
  | zero =>
    rw [Jet] at h ⊢
    obtain ⟨sm,C,hC,b⟩ := h
    refine ⟨fun r hr p hp => (sm r hr p hp).congr_of_eventuallyEq (e r hr p hp),
      C,hC, fun r hr p hp => ?_⟩
    rw [(e r hr p hp).eq_of_nhds]
    exact b r hr p hp
  | succ d ih =>
    rw [Jet] at h ⊢
    refine ⟨?_, fun v => ih (h.2 v) ?_⟩
    · have a := h.1
      rw [Jet] at a ⊢
      obtain ⟨sm,C,hC,b⟩ := a
      exact ⟨fun r hr p hp => (sm r hr p hp).congr_of_eventuallyEq (e r hr p hp),
        C,hC, fun r hr p hp => by rw [(e r hr p hp).eq_of_nhds]; exact b r hr p hp⟩
    · intro r hr p hp
      filter_upwards [(e r hr p hp).fderiv (𝕜 := ℝ)] with z hz
      exact DFunLike.congr_fun hz v

lemma Jet.add (h : Jet K s F d) (g : Jet K s G d) :
    Jet K s (fun r p => F r p + G r p) d := by
  have base {F G : ℝ → X → ℂ} (a : Jet K s F 0) (b : Jet K s G 0) :
      Jet K s (fun r p => F r p + G r p) 0 := by
    rw [Jet] at a b ⊢
    obtain ⟨u,C,hC,A⟩ := a
    obtain ⟨v,D,hD,B⟩ := b
    refine ⟨fun r hr p hp => (u r hr p hp).add (v r hr p hp),C+D,add_nonneg hC hD,?_⟩
    intro r hr p hp
    rw [add_mul]
    exact (norm_add_le _ _).trans (add_le_add (A r hr p hp) (B r hr p hp))
  induction d generalizing F G with
  | zero => exact base h g
  | succ d ih =>
    rw [Jet] at h g ⊢
    refine ⟨base h.1 g.1, fun v => (ih (h.2 v) (g.2 v)).congr ?_⟩
    intro r hr p hp
    have a := ((h.1.smooth hr hp).of_le (show 1 ≤ ∞ by simp)).eventually (by simp)
    have b := ((g.1.smooth hr hp).of_le (show 1 ≤ ∞ by simp)).eventually (by simp)
    filter_upwards [a,b] with z hz hz'
    exact DFunLike.congr_fun ((hz.differentiableAt (by simp)).hasFDerivAt.add
      (hz'.differentiableAt (by simp)).hasFDerivAt).fderiv v


lemma Jet.mul (h : Jet K s F d) (g : Jet K t G d) :
    Jet K (s+t) (fun r p => F r p * G r p) d := by
  have base {F G : ℝ → X → ℂ} (a : Jet K s F 0) (b : Jet K t G 0) :
      Jet K (s+t) (fun r p => F r p * G r p) 0 := by
    rw [Jet] at a b ⊢
    obtain ⟨u,C,hC,A⟩ := a
    obtain ⟨v,D,hD,B⟩ := b
    refine ⟨fun r hr p hp => (u r hr p hp).mul (v r hr p hp),C*D,mul_nonneg hC hD,?_⟩
    intro r hr p hp
    have rp : 0 < r := lt_of_lt_of_le zero_lt_one hr
    rw [norm_mul,Real.rpow_add rp,mul_mul_mul_comm]
    exact mul_le_mul (A r hr p hp) (B r hr p hp) (norm_nonneg _) (by positivity)
  induction d generalizing F G with
  | zero => exact base h g
  | succ d ih =>
    have low {a : ℝ} {H : ℝ → X → ℂ} (e : Jet K a H (d+1)) : Jet K a H d := by
      clear h g ih
      induction d generalizing H with
      | zero => exact e.base
      | succ d i =>
        rw [Jet] at e ⊢
        exact ⟨e.1,fun v => i (e.2 v)⟩
    have u := low h
    have v := low g
    rw [Jet] at h g ⊢
    refine ⟨base h.1 g.1, fun z => ((ih u (g.2 z)).add (ih (h.2 z) v)).congr ?_⟩
    intro r hr p hp
    have a := ((u.smooth hr hp).of_le (show 1 ≤ ∞ by simp)).eventually (by simp)
    have b := ((v.smooth hr hp).of_le (show 1 ≤ ∞ by simp)).eventually (by simp)
    filter_upwards [a,b] with q hq hq'
    have e := DFunLike.congr_fun ((hq.differentiableAt (by simp)).hasFDerivAt.mul
      (hq'.differentiableAt (by simp)).hasFDerivAt).fderiv z
    simpa only [dir,Pi.mul_def,add_apply,smul_apply,
      smul_eq_mul, mul_comm (G r q)] using e

lemma Jet.weight (hK : IsCompact K) (s : ℝ) (d : ℕ) {f : X → ℂ}
    (hf : ∀ p ∈ K, ContDiffAt ℝ ∞ f p) :
    Jet K s (fun r p => (r ^ s : ℝ) • f p) d := by
  have base {f : X → ℂ} (hf : ∀ p ∈ K, ContDiffAt ℝ ∞ f p) : Jet K s (fun r p => (r ^ s : ℝ) • f p) 0 := by
    obtain ⟨C,hC⟩ := hK.exists_bound_of_continuousOn
      (show ContinuousOn f K from fun p hp => (hf p hp).continuousAt.continuousWithinAt)
    rw [Jet]
    refine ⟨fun r _ p hp => (contDiffAt_const (c := r^s)).smul (hf p hp),|C|,abs_nonneg _,?_⟩
    intro r hr p hp
    have rp : 0 < r := lt_of_lt_of_le zero_lt_one hr
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (Real.rpow_pos_of_pos rp _),mul_comm]
    exact mul_le_mul_of_nonneg_right ((hC p hp).trans (le_abs_self _)) (by positivity)
  induction d generalizing f with
  | zero => exact base hf
  | succ d ih =>
    rw [Jet]
    refine ⟨base hf, fun v => ?_⟩
    have hv : ∀ p ∈ K, ContDiffAt ℝ ∞ (dir v f) p := fun p hp =>
      ((hf p hp).fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const
    apply (ih hv).congr
    intro r hr p hp
    filter_upwards [((hf p hp).of_le (show 1 ≤ ∞ by simp)).eventually (by simp)] with q hq
    exact DFunLike.congr_fun ((hq.differentiableAt (by simp)).hasFDerivAt.const_smul (r^s)).fderiv v

lemma Jet.fixed (hK : IsCompact K) (d : ℕ) {f : X → ℂ}
    (hf : ∀ p ∈ K, ContDiffAt ℝ ∞ f p) : Jet K 0 (fun _ => f) d := by
  simpa using Jet.weight hK 0 d hf

lemma Jet.sum {ι : Type} (I : Finset ι) {A : ι → ℝ → X → ℂ}
    (h : ∀ i ∈ I, Jet K s (A i) d) :
    Jet K s (fun r p => ∑ i ∈ I, A i r p) d := by
  classical
  induction I using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    clear h
    induction d with
    | zero =>
      rw [Jet]
      exact ⟨fun _ _ _ _ => contDiffAt_const,0,le_rfl,fun _ _ _ _ => by simp⟩
    | succ d ih =>
      rw [Jet]
      refine ⟨ih.base,fun v => ?_⟩
      apply ih.congr
      intro r hr p hp
      exact Eventually.of_forall fun q => by simp [dir]
  | @insert i I hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (by simp)).add (ih fun j hj => h j (by simp [hj]))

lemma Jet.comp [FiniteDimensional ℝ Y] {B : ℝ → Y → ℂ} {u : X → Y}
    (hK : IsCompact K) (hu : ∀ p ∈ K, ContDiffAt ℝ ∞ u p)
    (h : Jet (u '' K) s B d) : Jet K s (fun r => B r ∘ u) d := by
  have base {B : ℝ → Y → ℂ} (a : Jet (u '' K) s B 0) : Jet K s (fun r => B r ∘ u) 0 := by
    rw [Jet] at a ⊢
    obtain ⟨sm,C,hC,b⟩ := a
    exact ⟨fun r hr p hp => (sm r hr _ ⟨p,hp,rfl⟩).comp p (hu p hp),
      C,hC,fun r hr p hp => b r hr _ ⟨p,hp,rfl⟩⟩
  induction d generalizing B with
  | zero => exact base h
  | succ d ih =>
    rw [Jet] at h ⊢
    refine ⟨base h.1,fun v => ?_⟩
    let e := Module.finBasis ℝ Y
    let c := fun i p => ((e.coord i) (fderiv ℝ u p v) : ℂ)
    have hc (i) : Jet K 0 (fun _ => c i) d := by
      apply Jet.fixed hK
      intro p hp
      exact Complex.ofRealCLM.contDiff.contDiffAt.comp p
        ((e.coord i).toContinuousLinearMap.contDiff.contDiffAt.comp p
        (((hu p hp).fderiv_right (m := ∞) (by simp)).clm_apply (contDiffAt_const (c := v))))
    have a := Jet.sum Finset.univ (A := fun i r p => c i p * dir (e i) (B r) (u p))
      (fun i _ => (hc i).mul (ih (h.2 (e i))))
    rw [zero_add] at a
    apply a.congr
    intro r hr p hp
    have b := h.1.smooth hr (Set.mem_image_of_mem u hp)
    filter_upwards [((hu p hp).of_le (show 1 ≤ ∞ by simp)).eventually (by simp),
      (hu p hp).continuousAt.eventually ((b.of_le (show 1 ≤ ∞ by simp)).eventually (by simp))]
      with q hq hq'
    unfold dir
    rw [fderiv_comp q (hq'.differentiableAt (by simp)) (hq.differentiableAt (by simp)),
      ContinuousLinearMap.comp_apply]
    have he := congrArg (fderiv ℝ (B r) (u q)) (e.sum_repr (fderiv ℝ u q v))
    rw [map_sum] at he
    simp only [map_smul,Complex.real_smul] at he
    exact he.symm

end Jets

section Input
variable {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z] {N : ℕ}
  {a : Z × E N → ℂ} {m : ℝ} {U : Set Z} {K : Set (Z × E N)}

def mixedD (a : Z × E N → ℂ) (v : List Z) (w : List (E N)) :=
  partials (v.map (fun x => (x, 0)) ++ w.map (fun t => (0, t))) a

lemma mixedSmooth (ha : phaseSymbol U m a) (ho : IsOpen U) (v : List Z) (w : List (E N))
    {p : Z × E N} (hp : p.1 ∈ U) : ContDiffAt ℝ ∞ (mixedD a v w) p := by
  have sm (ds : List (Z × E N)) : ContDiffAt ℝ ∞ (partials ds a) p := by
    induction ds with
    | nil => exact ha.1.contDiffAt ((ho.prod isOpen_univ).mem_nhds ⟨hp,trivial⟩)
    | cons z ds ih =>
      exact (ih.fderiv_right (m := ∞) (by simp)).clm_apply (contDiffAt_const (c := z))
  exact sm _

lemma mixedSwap (ha : phaseSymbol U m a) (ho : IsOpen U) (v : List Z) (w : List (E N))
    (z : E N) {p : Z × E N} (hp : p.1 ∈ U) :
    fderiv ℝ (mixedD a v w) p (0,z) = mixedD a v (z::w) p := by
  induction v generalizing p with
  | nil => rfl
  | cons x v ih =>
    let f := mixedD a v w
    have sm := mixedSmooth ha ho v w (p := p) hp
    have eq (u t : Z × E N) : fderiv ℝ (dir u f) p t = fderiv ℝ (fderiv ℝ f) p t u := by
      have h := ((sm.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)).hasFDerivAt
      exact (DFunLike.congr_fun (h.clm_apply (hasFDerivAt_const u p)).fderiv t).trans (by simp [f])
    have ev : dir (0,z) f =ᶠ[𝓝 p] mixedD a v (z::w) := by
      filter_upwards [continuousAt_fst.eventually (ho.eventually_mem hp)] with q hq
      exact ih hq
    change fderiv ℝ (dir (x,0) f) p (0,z) = fderiv ℝ (mixedD a v (z::w)) p (x,0)
    rw [← ev.fderiv_eq,eq,eq]
    exact sm.isSymmSndFDerivAt (by simp) _ _

omit [NormedSpace ℝ Z] in
lemma weightBound (hK : IsCompact K) (hn : ∀ p ∈ K, p.2 ≠ 0) (s : ℝ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ r : ℝ, 1 ≤ r → ∀ p ∈ K, rho (r • p.2) ^ s ≤ D * r ^ s := by
  let f := fun q : ℝ × (Z × E N) => Real.sqrt (q.1^2 + ‖q.2.2‖^2)
  have cf : Continuous f := by unfold f; fun_prop
  have ct : ContinuousOn (fun q => f q ^ s) (Set.Icc (0 : ℝ) 1 ×ˢ K) := by
    apply cf.continuousOn.rpow_const
    intro q hq
    have hz := hn q.2 hq.2
    left
    unfold f
    positivity
  obtain ⟨D,hD⟩ := (isCompact_Icc.prod hK).exists_bound_of_continuousOn ct
  refine ⟨|D|,abs_nonneg _,?_⟩
  intro r hr p hp
  have rp : 0 < r := lt_of_lt_of_le zero_lt_one hr
  have b := hD (r⁻¹,p) ⟨⟨by positivity,inv_le_one_of_one_le₀ hr⟩,hp⟩
  have e : rho (r • p.2) = f (r⁻¹,p) * r := by
    simp only [rho,f,norm_smul,Real.norm_eq_abs,abs_of_pos rp]
    have hh : 1 + (r * ‖p.2‖)^2 = (r⁻¹^2 + ‖p.2‖^2)*r^2 := by field_simp
    rw [hh,Real.sqrt_mul (by positivity),Real.sqrt_sq rp.le]
  rw [e,Real.mul_rpow (by unfold f; positivity) rp.le]
  exact mul_le_mul_of_nonneg_right ((le_abs_self _).trans (b.trans (le_abs_self _))) (by positivity)

lemma symbolJet (ha : phaseSymbol U m a) (ho : IsOpen U)
    (hK : IsCompact K) (hu : ∀ p ∈ K, p.1 ∈ U) (hn : ∀ p ∈ K, p.2 ≠ 0) (d : ℕ) :
    Jet K m (fun r => a ∘ dilate r) d := by
  let A := fun (v : List Z) (w : List (E N)) (r : ℝ) (p : Z × E N) =>
    (r ^ w.length) • mixedD a v w (dilate r p)
  have base (v w) : Jet K m (A v w) 0 := by
    rw [Jet]
    refine ⟨?_,?_⟩
    · intro r hr p hp
      exact (contDiffAt_const (c := r ^ w.length)).smul
        ((mixedSmooth ha ho v w (p := dilate r p) (hu p hp)).comp p (dilate r : Z × E N →L[ℝ] Z × E N).contDiff.contDiffAt)
    · obtain ⟨C,hC,b⟩ := ha.2 (Prod.fst '' K) (Set.image_subset_iff.mpr hu)
        (hK.image continuous_fst) v w
      obtain ⟨D,hD,t⟩ := weightBound hK hn (m-w.length)
      refine ⟨C*D,mul_nonneg hC hD,?_⟩
      intro r hr p hp
      have rp : 0 < r := lt_of_lt_of_le zero_lt_one hr
      have h : ‖mixedD a v w (dilate r p)‖ ≤ C * rho (r • p.2) ^ (m-w.length) :=
        b _ ⟨⟨p,hp,rfl⟩,trivial⟩
      unfold A
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos (pow_pos rp _)]
      refine (mul_le_mul_of_nonneg_left (h.trans (mul_le_mul_of_nonneg_left (t r hr p hp) hC))
        (pow_pos rp w.length).le).trans_eq ?_
      rw [Real.rpow_sub rp, Real.rpow_natCast]
      field_simp
  have all (v w) : Jet K m (A v w) d := by
    induction d generalizing v w with
    | zero => exact base v w
    | succ d ih =>
      rw [Jet]
      refine ⟨base v w,fun z => ((ih (z.1::v) w).add (ih v (z.2::w))).congr ?_⟩
      intro r hr p hp
      filter_upwards [continuousAt_fst.eventually (ho.eventually_mem (hu p hp))] with q hq
      have hq' : (dilate r q).1 ∈ U := hq
      have e := (((mixedSmooth ha ho v w hq').differentiableAt (by simp)).hasFDerivAt.comp q
        (dilate r : Z × E N →L[ℝ] Z × E N).hasFDerivAt).const_smul (r ^ w.length)
      refine (DFunLike.congr_fun e.fderiv z).trans ?_
      change (r ^ w.length) • fderiv ℝ (mixedD a v w) (dilate r q) (dilate r z) =
        (r ^ w.length) • fderiv ℝ (mixedD a v w) (dilate r q) (z.1,0) +
        (r ^ (z.2::w).length) • mixedD a v (z.2::w) (dilate r q)
      rw [show dilate r z = (z.1,(0 : E N)) + r • ((0 : Z),z.2) by simp [dilate,Prod.smul_mk],
        map_add, map_smul, mixedSwap ha ho v w z.2 hq',smul_add,List.length_cons,pow_succ,mul_smul]
  simpa [A,mixedD,partials,Function.comp_def] using all [] []

end Input

lemma triangle (d : ℕ) (f : ℕ × ℕ → ℂ) :
    ∑ j ∈ Finset.range d, ∑ i ∈ Finset.antidiagonal j, f i =
    ∑ i ∈ Finset.range d, ∑ j ∈ Finset.range (d-i), f (i,j) := by
  induction d generalizing f with
  | zero => simp
  | succ d ih =>
    rw [Finset.sum_range_succ',Finset.sum_range_succ' (f := fun i =>
      ∑ j ∈ Finset.range (d+1-i), f (i,j))]
    simp only [Finset.Nat.sum_antidiagonal_succ, Finset.sum_add_distrib,
      Nat.add_sub_add_right,Nat.sub_zero]
    rw [ih (fun i => f (i.1+1,i.2)), Finset.sum_range_succ' (f := fun j => f (0,j))]
    simp
    ring

def remTerm {X : Type} (a : X → ℂ) (A : ℕ → X → ℂ) (d : ℕ) (p : X) :=
  a p - ∑ i ∈ Finset.range d, A i p

lemma remainder_mul (a c : ℂ) (A C : ℕ → ℂ) (d : ℕ) :
    a*c - (∑ j ∈ Finset.range d, ∑ i ∈ Finset.antidiagonal j, A i.1 * C i.2) =
      (a - ∑ i ∈ Finset.range d, A i)*c +
      ∑ i ∈ Finset.range d, A i * (c - ∑ j ∈ Finset.range (d-i), C j) := by
  rw [triangle d (fun i => A i.1 * C i.2),sub_mul,Finset.sum_mul]
  simp only [mul_sub,Finset.sum_sub_distrib,Finset.mul_sum]
  ring

section Estimate
variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {K : Set X} {s t : ℝ} {F : ℝ → X → ℂ}

lemma Jet.bound (ds : List X) (h : Jet K s F ds.length) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r : ℝ, 1 ≤ r → ∀ p ∈ K, ‖partials ds (F r) p‖ ≤ C * r ^ s := by
  induction ds using List.reverseRecOn generalizing F with
  | nil =>
    rw [List.length_nil,Jet] at h
    exact h.2
  | append_singleton l v ih =>
    rw [List.length_append,List.length_singleton,Jet] at h
    simp only [partials,List.foldr_append,List.foldr_cons,List.foldr_nil]
    exact ih (h.2 v)

variable {N : ℕ} {U : Set Y} {u : X → Y × E N}
  {a : Y × E N → ℂ} {A : ℕ → Y × E N → ℂ} {σ : E N → ℂ}

def truncCoeff (σ : E N → ℂ) (A : ℕ → Y × E N → ℂ) (i : ℕ) (p : Y × E N) :=
  σ p.2 * A i p

lemma pullRemainder [FiniteDimensional ℝ Y]
    (hK : IsCompact K) (hu : ∀ p ∈ K, ContDiffAt ℝ ∞ u p)
    (hU : IsOpen U) (hb : ∀ p ∈ K, (u p).1 ∈ U) (hn : ∀ p ∈ K, (u p).2 ≠ 0)
    (ha : phaseSymbol U s a)
    (hA : ∀ d : ℕ, 0 < d → phaseSymbol U (s-d) (remTerm a (truncCoeff σ A) d))
    (d l : ℕ) :
    Jet K (s-d) (fun r p => remTerm a (truncCoeff σ A) d (dilate r (u p))) l := by
  have sym : phaseSymbol U (s-d) (remTerm a (truncCoeff σ A) d) := by
    cases d with
    | zero => rw [show remTerm a (truncCoeff σ A) 0 = a by ext; simp [remTerm]]; simpa using ha
    | succ d => exact hA _ (Nat.succ_pos _)
  exact Jet.comp (u := u) hK hu (symbolJet sym hU
    (hK.image_of_continuousOn fun p hp => (hu p hp).continuousAt.continuousWithinAt)
    (by rintro _ ⟨p,hp,rfl⟩; exact hb p hp)
    (by rintro _ ⟨p,hp,rfl⟩; exact hn p hp) l)

lemma Jet.up {d : ℕ} (h : Jet K s F d) (e : s ≤ t) : Jet K t F d := by
  have b {F : ℝ → X → ℂ} (a : Jet K s F 0) : Jet K t F 0 := by
    rw [Jet] at a ⊢
    obtain ⟨u,C,hC,v⟩ := a
    exact ⟨u,C,hC,fun r hr p hp => (v r hr p hp).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hr e) hC)⟩
  induction d generalizing F with
  | zero => exact b h
  | succ d ih =>
    rw [Jet] at h ⊢
    exact ⟨b h.1,fun v => ih (h.2 v)⟩

lemma productJets {f g : ℝ → X → ℂ} {B C : ℕ → ℝ → X → ℂ}
    (hK : IsCompact K) (l d : ℕ)
    (hf : ∀ i : ℕ, Jet K (s-i) (fun r p => f r p - ∑ j ∈ Finset.range i, B j r p) l)
    (hg : ∀ i : ℕ, Jet K (t-i) (fun r p => g r p - ∑ j ∈ Finset.range i, C j r p) l) :
    Jet K (s+t-d) (fun r p => f r p * g r p -
      ∑ j ∈ Finset.range d, ∑ i ∈ Finset.antidiagonal j, B i.1 r p * C i.2 r p) l := by
  have hB (i : ℕ) : Jet K (s-i) (B i) l := by
    have neg := Jet.fixed hK l (f := fun _ => (-1 : ℂ)) (fun _ _ => contDiffAt_const)
    have u := neg.mul ((hf (i+1)).up (t := s-i) (by push_cast; linarith))
    rw [zero_add] at u
    apply ((hf i).add u).congr
    intro r hr p hp
    apply Eventually.of_forall
    intro z
    dsimp only
    rw [Finset.sum_range_succ]
    ring
  have h0 : Jet K t g l := by simpa using hg 0
  have main := (hf d).mul h0
  rw [show s-d+t = s+t-d by ring] at main
  let T := fun i r p => B i r p * (g r p - ∑ j ∈ Finset.range (d-i), C j r p)
  have row (i) (hi : i ∈ Finset.range d) : Jet K (s+t-d) (T i) l := by
    rw [show s+t-d = s-i+(t-↑(d-i)) by rw [Nat.cast_sub (Finset.mem_range.mp hi).le]; ring]
    exact (hB i).mul (hg (d-i))
  apply (main.add (Jet.sum _ row)).congr
  intro r hr p hp
  exact Eventually.of_forall fun z => remainder_mul (f r z) (g r z)
    (fun i => B i r z) (fun i => C i r z) d

omit [NormedSpace ℝ X] in
lemma largeCut (hK : IsCompact K) {v : X → E N}
    (hv : Continuous v) (hn : ∀ p ∈ K, v p ≠ 0) (hσ : SymbolCutoff σ) :
    ∃ R : ℝ, ∀ r : ℝ, 1 ≤ r → R < r → ∀ p ∈ K, ∀ᶠ z in 𝓝 p, σ (r • v z) = 1 := by
  obtain ⟨D,hd⟩ := hσ.2.2
  obtain ⟨C,hC⟩ := hK.exists_bound_of_continuousOn
    (hv.norm.continuousOn.inv₀ fun p hp => norm_ne_zero_iff.mpr (hn p hp))
  refine ⟨|D| * C,?_⟩
  intro r hr hr' p hp
  have e : D < ‖r • v p‖ := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by linarith : 0 < r)]
    apply lt_of_le_of_lt (le_abs_self _)
    rw [← div_lt_iff₀ (norm_pos_iff.mpr (hn p hp)),div_eq_mul_inv]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left
      ((le_abs_self _).trans (hC p hp)) (abs_nonneg _)) hr'
  exact ((((continuous_const (y := r)).smul hv : Continuous (fun z => r • v z)).norm.continuousAt.eventually
    (lt_mem_nhds e))).mono fun z hz => hd _ hz

end Estimate

section Transfer
variable {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z] {N : ℕ}
    {Ω : Set (Z × E N)} {ψ a : Z × E N → ℂ} {m : ℝ}

lemma fromJets (hc : PhaseCone Ω) (hl : angularLocalization Ω ψ)
    (hs : tsupport a ⊆ tsupport ψ)
    (work : ∀ K ⊆ Ω, IsCompact K → ∀ l : ℕ, ∃ (F : ℝ → Z × E N → ℂ) (R : ℝ),
      Jet K m F l ∧ ∀ r : ℝ, 1 ≤ r → R < r → ∀ p ∈ K, a ∘ dilate r =ᶠ[𝓝 p] F r) :
    ScaledBounds m a := by
  obtain ⟨B,hB,hsub,hloc⟩ := hl
  let f := fun p : ℝ × (Z × E N) => (p.2.1,p.1 • p.2.2)
  let K := f '' (Set.Icc (1/2 : ℝ) 1 ×ˢ B)
  have hK : IsCompact K := (isCompact_Icc.prod hB).image (by unfold f; fun_prop)
  have hS : K ⊆ Ω := by
    rintro _ ⟨⟨u,z⟩,⟨hu,hz⟩,rfl⟩
    exact (hc.2 z (hsub hz)).2 u (lt_of_lt_of_le (by norm_num) hu.1)
  intro v w
  let ds := v.map (fun x => (x, (0 : E N))) ++ w.map (fun t => ((0 : Z), t))
  obtain ⟨F,R,hF,e⟩ := work K hS hK ds.length
  obtain ⟨C,hC,b⟩ := Jet.bound ds hF
  refine ⟨C,max 1 R,hC,?_⟩
  intro q hq hlarge
  have ht := (max_lt_iff.mp hlarge).1
  let r := rho q.2
  have rp : 0 < r := by unfold r rho; positivity
  have rs : r^2 = 1 + ‖q.2‖^2 := Real.sq_sqrt (by positivity)
  have h₁ : ‖q.2‖ ≤ r := by nlinarith
  have h₂ : r ≤ 2*‖q.2‖ := by nlinarith
  have hr : 1 ≤ r := ht.le.trans h₁
  let p := (q.1,r⁻¹ • q.2)
  have hp : p ∈ K := by
    have ht' : 0 < ‖q.2‖ := by linarith
    refine ⟨(‖q.2‖/r,(q.1,‖q.2‖⁻¹ • q.2)),⟨⟨(le_div_iff₀ rp).mpr (by linarith),
      (div_le_one rp).mpr h₁⟩,hloc q (hs hq) (norm_pos_iff.mp ht')⟩,?_⟩
    simp only [f,p,smul_smul]
    rw [show ‖q.2‖/r*‖q.2‖⁻¹ = r⁻¹ by field_simp]
  have he := e r hr (lt_of_lt_of_le (max_lt_iff.mp hlarge).2 h₁) p hp
  have eq (l : List (Z × E N)) : partials l (a ∘ dilate r) =ᶠ[𝓝 p] partials l (F r) := by
    induction l with
    | nil => exact he
    | cons z l ih => exact (ih.fderiv (𝕜 := ℝ)).mono fun _ hz => DFunLike.congr_fun hz z
  change ‖partials ds (a ∘ dilate r) p‖ ≤ C * r ^ m
  rw [(eq ds).eq_of_nhds]
  exact b r hr p hp
end Transfer

section Final
variable {U : Set (E x × E y)} {V : Set (E y × E w)}
  {ψ : Point x w n k y → ℂ} {χ : E (n+k+y) → ℂ}
  {a : Leg x y n → ℂ} {c : Leg y w k → ℂ}
  {A : ℕ → Leg x y n → ℂ} {C : ℕ → Leg y w k → ℂ}
  {σ : E n → ℂ} {τ : E k → ℂ} {s t : ℝ}

def multiplier (L : Coordinates n k y) (ψ : Point x w n k y → ℂ) (q : Point x w n k y) :=
  ψ q * ((radius (L q.2) ^ y)⁻¹ : ℝ)

lemma multiplier_scale (P : Patch L b U V S ψ) (hq : q ∈ S) {r : ℝ} (hr : 0 < r) :
    multiplier L ψ (dilate r q) = (r ^ (-(y : ℝ)) : ℝ) • multiplier L ψ q := by
  have e : radius (L (r • q.2)) = r * radius (L q.2) := by
    simp only [map_smul,radius,Prod.smul_fst,Prod.smul_snd,norm_smul,Real.norm_eq_abs,
      abs_of_pos hr,mul_pow,← mul_add,Real.sqrt_mul (sq_nonneg r),Real.sqrt_sq hr.le]
  change ψ (q.1,r • q.2) * ((radius (L (r • q.2)) ^ y)⁻¹ : ℝ) = _
  rw [P.hom q hq r hr,e,Real.rpow_neg hr.le,Real.rpow_natCast]
  simp only [multiplier,mul_pow,mul_inv_rev,Complex.real_smul,Complex.ofReal_mul]
  ring

lemma termScale {r : ℝ} (hr : 0 < r) (q : Point x w n k y) :
    term L b ψ a c (dilate r q) = multiplier L ψ (dilate r q) *
      (a (dilate r (left L b q)) * c (dilate r (right L b q))) := by
  have l : left L b (dilate r q) = dilate r (left L b q) := by
    change left L b (q.1,r • q.2) = ((left L b q).1,r • (left L b q).2)
    simp only [left,map_smul,decode_scale b _ hr,Prod.smul_fst]
  have u : right L b (dilate r q) = dilate r (right L b q) := by
    change right L b (q.1,r • q.2) = ((right L b q).1,r • (right L b q).2)
    simp only [right,map_smul,decode_scale b _ hr,Prod.smul_snd,Prod.smul_fst]
  unfold term multiplier
  rw [l,u,mul_assoc _ (a _)]

lemma Patch.estimates (P : Patch L b U V S ψ) (hχ : SymbolCutoff χ)
    (ha : phaseSymbol U s a) (hc : phaseSymbol V t c)
    (hσ : SymbolCutoff σ) (hτ : SymbolCutoff τ)
    (hA : ∀ d : ℕ, 0 < d → phaseSymbol U (s-d) (remTerm a (truncCoeff σ A) d))
    (hC : ∀ d : ℕ, 0 < d → phaseSymbol V (t-d) (remTerm c (truncCoeff τ C) d))
    (d : ℕ) :
    ScaledBounds (s+t-y-d) (fun p => χ p.2 * term L b ψ a c p -
      ∑ j ∈ Finset.range d, χ p.2 * coefficient L b ψ A C j p) := by
  apply fromJets P.cone P.loc
  · apply closure_mono
    intro p hp
    by_contra h
    have hz : ψ p = 0 := not_ne_iff.mp h
    apply hp
    simp [term,coefficient,hz]
  intro K hS hK l
  have h₁ (p) (hp : p ∈ K) := (P.legs p (hS hp)).2.2.1
  have h₂ (p) (hp : p ∈ K) := (P.legs p (hS hp)).2.2.2
  have du (p) (hp : p ∈ K) := (unpackSmooth L b (h₁ p hp)).comp p contDiffAt_snd
  have dl' : ∀ p ∈ K, ContDiffAt ℝ ∞ (left L b : Point x w n k y → _) p := by
    intro p hp
    exact (contDiffAt_fst.fst.prodMk (du p hp).snd.snd).prodMk (du p hp).fst
  have dr' : ∀ p ∈ K, ContDiffAt ℝ ∞ (right L b : Point x w n k y → _) p := by
    intro p hp
    exact ((du p hp).snd.snd.prodMk contDiffAt_fst.snd).prodMk (du p hp).snd.fst
  have dm : ∀ p ∈ K, ContDiffAt ℝ ∞ (multiplier L ψ) p := by
    intro p hp
    have dp := P.sm.contDiffAt ((isOpen_ne_fun continuous_snd continuous_const).mem_nhds
      (show p ∈ {z : Point x w n k y | z.2 ≠ 0} from (P.cone.2 p (hS hp)).1))
    have dj := (((radSmooth (h₁ p hp)).pow y).inv (pow_ne_zero _ (radpos (h₁ p hp)).ne')).comp p
      (L.contDiff.contDiffAt.comp p contDiffAt_snd)
    exact dp.mul (Complex.ofRealCLM.contDiff.contDiffAt.comp p dj)
  have m := Jet.weight hK (-(y : ℝ)) l dm
  have main := productJets (s := s) (t := t)
    (f := fun r p => a (dilate r (left L b p)))
    (g := fun r p => c (dilate r (right L b p)))
    (B := fun i r p => truncCoeff σ A i (dilate r (left L b p)))
    (C := fun i r p => truncCoeff τ C i (dilate r (right L b p)))
    hK l d
    (fun i => pullRemainder hK dl' P.ou (fun p hp => (P.legs p (hS hp)).1) h₁ ha hA i l)
    (fun i => pullRemainder hK dr' P.ov (fun p hp => (P.legs p (hS hp)).2.1) h₂ hc hC i l)
  have total := m.mul main
  rw [show -(y : ℝ)+(s+t-d) = s+t-y-d by ring] at total
  obtain ⟨R₁,e₁⟩ := largeCut hK (v := fun p => (L p.2).1) (by fun_prop) h₁ hσ
  obtain ⟨R₂,e₂⟩ := largeCut hK (v := fun p => (L p.2).2.1) (by fun_prop) h₂ hτ
  obtain ⟨R₃,e₃⟩ := largeCut hK (v := Prod.snd) continuous_snd
    (fun p hp => (P.cone.2 p (hS hp)).1) hχ
  refine ⟨_,max (max R₁ R₂) R₃,total,?_⟩
  intro r hr hr' p hp
  have rp : 0 < r := lt_of_lt_of_le zero_lt_one hr
  simp only [max_lt_iff] at hr'
  filter_upwards [P.cone.1.mem_nhds (hS hp),e₁ r hr hr'.1.1 p hp,
    e₂ r hr hr'.1.2 p hp,e₃ r hr hr'.2 p hp] with z hz h1 h2 h3
  have a1 : σ (dilate r (left L b z)).2 = 1 := h1
  have a2 : τ (dilate r (right L b z)).2 = 1 := h2
  have a3 : χ (dilate r z).2 = 1 := h3
  simp only [Function.comp_apply, coefficient, truncCoeff, a1,a2,a3,one_mul,
    termScale rp, multiplier_scale P hz rp, mul_sub, Finset.mul_sum]

end Final

theorem amplitude : Expected.amplitude := by
  intro x y w n k L b U V S m₁ m₂ a c χ ψ ou ov cone legs ha hc hχ loc sm hom
  have P : Patch L b U V S ψ := ⟨ou,ov,cone,legs,loc,sm,hom⟩
  obtain ⟨ha,σ,A,hσ,hA,ra⟩ := ha
  obtain ⟨hc,τ,C,hτ,hC,rc⟩ := hc
  rw [← (normalization x y w n k m₁ m₂).1]
  have out := classical_of_scaled (P.cutSmooth hχ ha.1 hc.1) hχ (P.coefficients hA hC)
    (P.estimates (A := A) (C := C) hχ ha hc hσ hτ ra rc)
  simpa only [term,mul_assoc] using out

end JointExpansions.AN19.Matching
