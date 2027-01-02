import Mathlib.Analysis.Complex.MeanValue
import Mathlib.LinearAlgebra.Projection
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.Tactic.Module
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.Pencil
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.BundleTransport
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.Complement
noncomputable section
namespace IndexGeometry.TOP05.Pencil
open PencilSpec PlaneBundle Transport
universe u
variable {X : Type u} [TopologicalSpace X]

/-! ### Normalization of constant and coordinate pencils -/

def zeroHom (A B : PlaneBundle ℂ X) : A.Hom B where
  linear _ := 0
  continuous := by
    have h : Continuous (fun x => B.point x 0) := by
      apply local_rank B.rank
      intro n
      apply (level_cont B n id (fun _ => 0)).mpr
      simp only [map_zero]
      exact Bundle.Trivialization.continuous_zeroSection ℂ
    exact h.comp (proj_cont A)

lemma scalarSplit {U V W : Type} [AddCommGroup U] [AddCommGroup V] [AddCommGroup W]
    [Module ℂ U] [Module ℂ V] [Module ℂ W] (f : (U × V) ≃ₗ[ℂ] W)
    (d : Module.End ℂ U) (g : Module.End ℂ V) (r : ℂ)
    (h : ∀ w, f.conj (d.prodMap g) (r • w) = w) (v : U) : r • d v = v := by
  have hh := h (f (v,0))
  rw [map_smul, LinearEquiv.conj_apply_apply, LinearEquiv.symm_apply_apply, ← map_smul] at hh
  exact congrArg Prod.fst (f.injective hh)

theorem coordinate : coordinateType.{u} := by
  rintro X _ _ _ E P L h ⟨t,Q,e,d,g,ht,⟨j,p,hp⟩,he,_,hg⟩
  have hz (x : X) (v : Q.Fiber x) : v = 0 := by
    let f := (coords P Q x).trans (fiberIso e x)
    let G : Module.End ℂ (Q.Fiber x) := g.linear x
    let D : Module.End ℂ (P.Fiber x) := d.linear x
    have hh := LinearMap.congr_fun (he x) (f (0,v))
    rw [lead, (h x).1, (h x).2] at hh
    change f.conj (D.prodMap G) (f (0,v) + (t : ℂ) • (0 : E.Fiber x)) =
      (t : ℂ) • f (0,v) + 0 at hh
    rw [smul_zero, add_zero, add_zero, LinearEquiv.conj_apply_apply,
      LinearEquiv.symm_apply_apply, ← map_smul] at hh
    have hv : G v = (t : ℂ) • v := congrArg Prod.snd (f.injective hh)
    apply (hg x t (by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht.1]
                      exact ht.2.1.le)).1
    change (t : ℂ) • v - G v = (t : ℂ) • (0 : Q.Fiber x) - G 0
    simp [hv]
  refine ⟨⟨j,p,?_,?_⟩⟩
  · intro x v
    rw [(hp x).1, (hp x).2, LinearEquiv.symm_apply_apply]
  · intro x w
    let f := (coords P Q x).trans (fiberIso e x)
    rw [(hp x).2, (hp x).1]
    change f ((f.symm w).1,0) = w
    rw [← hz x (f.symm w).2, Prod.mk.eta, LinearEquiv.apply_symm_apply]

theorem constant : constantType.{u} := by
  rintro X _ _ _ E P L h ⟨t,Q,e,d,g,ht,_,he,hd,_⟩
  have hz (x : X) (v : P.Fiber x) : v = 0 := by
    let f := (coords P Q x).trans (fiberIso e x)
    let D : Module.End ℂ (P.Fiber x) := d.linear x
    have hv : (t : ℂ) • D v = v := by
      refine scalarSplit f D (g.linear x) _ ?_ v
      intro w
      have hh := LinearMap.congr_fun (he x) w
      rw [lead, (h x).1, (h x).2] at hh
      change f.conj (D.prodMap (g.linear x)) (0 + (t : ℂ) • w) = (t : ℂ) • (0 : E.Fiber x) + w at hh
      simpa using hh
    by_cases ht0 : t = 0
    · simpa [ht0] using hv.symm
    have heq : (t : ℂ)⁻¹ • v = D v :=
      (inv_smul_eq_iff₀ (by exact_mod_cast ht0 : (t : ℂ) ≠ 0)).mpr hv.symm
    apply (hd x (t : ℂ)⁻¹ (by
      rw [norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht.1]
      exact one_le_inv₀ (lt_of_le_of_ne ht.1 (Ne.symm ht0)) |>.mpr ht.2.1.le)).1
    change (t : ℂ)⁻¹ • v - D v = (t : ℂ)⁻¹ • (0 : P.Fiber x) - D 0
    simp [heq]
  refine ⟨⟨zeroHom _ _,zeroHom _ _,fun x v => (hz x v).symm,?_⟩⟩
  intro x w
  change (0 : Fin 0 → ℂ) = w
  exact Subsingleton.elim _ _

/-! ### Uniform invertibility via an embedding into a trivial bundle -/

lemma ambient [CompactSpace X] [T2Space X] (E : PlaneBundle ℂ X) :
    ∃ (N : ℕ) (i : ∀ x, E.Fiber x →ₗ[ℂ] (Fin N → ℂ))
      (r : ∀ x, (Fin N → ℂ) →ₗ[ℂ] E.Fiber x),
      (∀ x v, r x (i x v) = v) ∧
      Continuous (fun p : E.Total => i (E.proj p) (E.vector p)) ∧
      Continuous (fun p : X × (Fin N → ℂ) => E.point p.1 (r p.1 p.2)) := by
  obtain ⟨_,g,N,A,_,h⟩ := Complement.compact E
  unfold Complement.Realizes at h
  choose j k hj hk he _ using h
  let i := fun x => j (E.rank x) ⟨x,rfl⟩
  let r := fun x => k (E.rank x) ⟨x,rfl⟩
  refine ⟨N,i,r,fun x => he _ _,?_,?_⟩
  · apply continuous_sigma_iff.mpr
    intro n
    apply (hj n).congr
    rintro ⟨⟨x,hx⟩,v⟩
    subst n
    rfl
  · apply local_rank (E.rank.comp ContinuousMap.fst)
    intro n
    let a : Level (E.rank.comp (ContinuousMap.fst : C(X × (Fin N → ℂ),X))) n →
        Level E.rank n × (Fin N → ℂ) := fun p => (⟨p.val.1,p.property⟩,p.val.2)
    have ca : Continuous a := (continuous_subtype_val.fst.subtype_mk _).prodMk
      continuous_subtype_val.snd
    apply (continuous_sigmaMk.comp ((hk n).comp ca)).congr
    rintro ⟨⟨x,v⟩,hx⟩
    change E.rank x = n at hx
    subst n
    rfl

open Set Metric
lemma tube {Y : Type*} [TopologicalSpace Y] [CompactSpace Y]
    (U : Set (ℝ × Y)) (ho : IsOpen U) (h : ∀ y, (1,y) ∈ U) :
    ∃ t : ℝ, 0 ≤ t ∧ t < 1 ∧ ∀ s ∈ Icc t 1, ∀ y, (s,y) ∈ U := by
  obtain ⟨a,b,ha,_,ha1,hb,hab⟩ := generalized_tube_lemma
    (isCompact_singleton (x := (1 : ℝ))) isCompact_univ ho (by
      rintro ⟨s,y⟩ ⟨hs,_⟩
      exact (show s = 1 from hs).symm ▸ h y)
  obtain ⟨ε,hε,hball⟩ := Metric.isOpen_iff.mp ha 1 (ha1 rfl)
  refine ⟨max 0 (1 - ε/2),le_max_left _ _,max_lt (by norm_num) (by linarith),?_⟩
  rintro s ⟨hs,hs'⟩ y
  apply hab
  refine ⟨hball ?_,hb (mem_univ y)⟩
  rw [mem_ball, Real.dist_eq, abs_lt]
  constructor <;> linarith [le_trans (le_max_right _ _) hs]

theorem existence : existenceType.{u} := by
  intro X _ _ _ E L
  obtain ⟨N,i,r,hi,ci,cr⟩ := ambient E
  let V := Fin N → ℂ
  let Y := X × sphere (0 : V) 1
  let : CompactSpace (sphere (0 : V) 1) := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  let w : Y → V := fun y => y.2.val
  let v := fun y : Y => r y.1 (w y)
  have cw : Continuous w := continuous_subtype_val.comp continuous_snd
  have cv : Continuous (fun y : Y => E.point y.1 (v y)) :=
    cr.comp (continuous_fst.prodMk cw)
  let T := fun (a : E.Hom E) (y : Y) => i y.1 (a.linear y.1 (v y))
  have ct (a : E.Hom E) : Continuous (T a) :=
    ci.comp (hom_cont a Prod.fst v cv)
  let U : Set (ℝ × Y) := {p | i p.2.1 (v p.2) ≠ w p.2 ∨
    T L.a p.2 + (p.1 : ℂ) • T L.b p.2 ≠ 0}
  have ho : IsOpen U := (isOpen_ne_fun ((show Continuous (fun y : Y =>
    i y.1 (v y)) from ci.comp cv).comp continuous_snd) (cw.comp continuous_snd)).union
      (isOpen_ne_fun (((ct L.a).comp continuous_snd).add
        ((Complex.continuous_ofReal.comp continuous_fst).smul ((ct L.b).comp continuous_snd)))
          continuous_const)
  have eq (y : Y) (s : ℝ) : T L.a y + (s : ℂ) • T L.b y = i y.1 (lead L s y.1 (v y)) := by
    change _ = i y.1 (L.a.linear y.1 (v y) + (s : ℂ) • L.b.linear y.1 (v y))
    let a : E.Fiber y.1 := L.a.linear y.1 (v y)
    let b : E.Fiber y.1 := L.b.linear y.1 (v y)
    exact ((map_add (i y.1) a ((s : ℂ) • b)).trans (congrArg (i y.1 a + ·)
      (map_smul (i y.1) (s : ℂ) b))).symm
  have h (y : Y) : ((1 : ℝ),y) ∈ U := by
    apply or_iff_not_imp_left.mpr
    intro hn he
    rw [eq] at he
    have inj : Function.Injective (lead L 1 y.1) := by
      have hh := (L.regular y.1 1).1
      have hz : BottSpec.z 1 = 1 := rfl
      simp only [hz, one_smul] at hh
      simp only [lead,Complex.ofReal_one, one_smul]
      exact hh
    have hv : v y = 0 := inj (by rw [← hi y.1 (lead L 1 y.1 (v y)), he, map_zero, map_zero])
    have hw : w y = 0 := (not_not.mp hn).symm.trans (by rw [hv,map_zero])
    have hm : dist (w y) 0 = 1 := y.2.property
    simp [hw] at hm
  obtain ⟨t,ht,ht',hu⟩ := tube U ho h
  refine ⟨t,ht,ht',?_⟩
  intro s hs x
  suffices hinj : Function.Injective (lead L s x) from
    ⟨hinj,LinearMap.injective_iff_surjective.mp hinj⟩
  apply LinearMap.ker_eq_bot.mp
  rw [LinearMap.ker_eq_bot']
  intro u hu0
  by_contra hn
  have hn' : i x u ≠ 0 := fun e => hn (by rw [← hi x u,e,map_zero])
  let c : ℂ := (‖i x u‖ : ℂ)⁻¹
  have hc : c • i x u ∈ sphere (0 : V) 1 := by
    rw [mem_sphere, dist_zero_right,norm_smul]
    simp [c,inv_mul_cancel₀ (norm_ne_zero_iff.mpr hn')]
  let y : Y := (x,⟨_,hc⟩)
  have hy : v y = c • u := by
    change r x (c • i x u) = _
    rw [map_smul,hi]
  rcases hu s hs y with hne|hne
  · apply hne
    rw [hy,map_smul]
  · apply hne
    rw [eq,hy,map_smul,hu0,smul_zero,map_zero]


/-! ### Möbius substitution and blockwise invertibility -/

open scoped ComplexConjugate
lemma mobius (w : Circle) (s : ℝ) (hs : 0 ≤ s) (hs' : s < 1) :
    let c := (1 : ℂ) + s * (w : ℂ)
    c ≠ 0 ∧ ∃ u : Circle, c * (u : ℂ) = (w : ℂ) + s := by
  intro c
  have hc : c ≠ 0 := by
    intro h
    have he : (s : ℂ) * (w : ℂ) = -1 := eq_neg_of_add_eq_zero_left (add_comm _ _ |>.trans h)
    have := congrArg norm he
    rw [norm_mul, w.norm_coe, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hs,
      norm_neg, norm_one] at this
    exact hs'.ne this
  have hw : (w : ℂ) + s = (w : ℂ) * conj c := by
    unfold c
    rw [map_add, map_one, map_mul, Complex.conj_ofReal, ← Circle.coe_inv_eq_conj,
      Circle.coe_inv, mul_add, mul_one, mul_left_comm, mul_inv_cancel₀ (Circle.coe_ne_zero w),
      mul_one]
  refine ⟨hc,⟨((w : ℂ) + s) / c,mem_sphere_zero_iff_norm.mpr ?_⟩,?_⟩
  · rw [norm_div, hw, norm_mul, w.norm_coe, one_mul, Complex.norm_conj, div_self (norm_ne_zero_iff.mpr hc)]
  · exact mul_div_cancel₀ _ hc

section
variable {V : Type} [AddCommGroup V] [Module ℂ V]

lemma scale_bijective (c : ℂ) (hc : c ≠ 0) (A : Module.End ℂ V)
    (h : Function.Bijective A) : Function.Bijective (c • A) :=
  (LinearEquiv.smulOfNeZero ℂ V c hc).bijective.comp h

lemma transform (a b : Module.End ℂ V)
    (h : ∀ w : Circle, Function.Bijective ((w : ℂ) • a + b))
    (s : ℝ) (hs : 0 ≤ s) (hs' : s < 1) (w : Circle) :
    Function.Bijective ((w : ℂ) • (a + (s : ℂ) • b) + ((s : ℂ) • a + b)) := by
  obtain ⟨hc,u,hu⟩ := mobius w s hs hs'
  have hb := scale_bijective _ hc _ (h u)
  rw [smul_add, smul_smul, hu, add_smul, add_smul, one_smul, mul_comm (s : ℂ),
    ← smul_smul] at hb
  rw [smul_add, show (w : ℂ) • a + (w : ℂ) • (s : ℂ) • b + ((s : ℂ) • a + b) =
    (w : ℂ) • a + (s : ℂ) • a + (b + (w : ℂ) • (s : ℂ) • b) by abel]
  exact hb

lemma inside (d : Module.End ℂ V)
    (h : ∀ r : ℂ, 1 ≤ ‖r‖ → Function.Bijective (r • (1 : Module.End ℂ V) - d))
    (s : ℝ) (hs : 0 ≤ s) (hs' : s ≤ 1) (w : Circle) :
    Function.Bijective ((w : ℂ) • (1 : Module.End ℂ V) + (s : ℂ) • d) := by
  by_cases hz : s = 0
  · rw [hz,Complex.ofReal_zero,zero_smul,add_zero]
    exact scale_bijective _ (Circle.coe_ne_zero w) _ Function.bijective_id
  have hn : (s : ℂ) ≠ 0 := by exact_mod_cast hz
  have hr : 1 ≤ ‖-(w : ℂ) / s‖ := by
    rw [norm_div,norm_neg,w.norm_coe,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hs]
    exact (le_div_iff₀ (lt_of_le_of_ne hs (Ne.symm hz))).mpr (by simpa)
  have hb := scale_bijective _ (neg_ne_zero.mpr hn) _ (h _ hr)
  rw [smul_sub,smul_smul,neg_div,neg_mul_neg, mul_div_cancel₀ _ hn,neg_smul,sub_neg_eq_add] at hb
  exact hb

lemma outside (g : Module.End ℂ V)
    (h : ∀ r : ℂ, ‖r‖ ≤ 1 → Function.Bijective (r • (1 : Module.End ℂ V) - g))
    (s : ℝ) (hs : 0 ≤ s) (hs' : s ≤ 1) (w : Circle) :
    Function.Bijective (((s : ℂ) * (w : ℂ)) • (1 : Module.End ℂ V) + g) := by
  have hr : ‖-((s : ℂ) * (w : ℂ))‖ ≤ 1 := by
    rw [norm_neg,norm_mul,w.norm_coe,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hs]
    exact hs'
  have hb := scale_bijective (-1) (by norm_num) _ (h _ hr)
  rw [neg_one_smul,neg_smul,neg_sub,sub_neg_eq_add,add_comm] at hb
  exact hb
end

/-! ### Comparison of spectral subspaces for different normalization parameters -/

lemma diskRatio (s t : ℝ) (hs : 0 ≤ s) (hs' : s < 1) (ht : 0 ≤ t) (ht' : t < 1)
    (z : ℂ) (hz : ‖z‖ < 1) :
    ‖((s : ℂ) - t) + (1 - s * (t : ℂ)) * z‖ < ‖1 - s * (t : ℂ) + (s - t : ℂ) * z‖ := by
  have h : 0 < (1-s^2)*(1-t^2)*(1-‖z‖^2) :=
    mul_pos (mul_pos (by nlinarith) (by nlinarith)) (by nlinarith [norm_nonneg z])
  apply lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _)
  rw [Complex.sq_norm, Complex.sq_norm]
  rw [Complex.sq_norm] at h
  simp only [Complex.normSq_apply,Complex.add_re,Complex.add_im,Complex.sub_re,
    Complex.sub_im,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
    Complex.one_re,Complex.one_im] at h ⊢
  linarith only [h]

section
variable {U V : Type} [AddCommGroup U] [Module ℂ U] [FiniteDimensional ℂ U]
    [AddCommGroup V] [Module ℂ V]

lemma noCross (d : Module.End ℂ U) (g : Module.End ℂ V) (T : U →ₗ[ℂ] V)
    (hd : ∀ r : ℂ, 1 ≤ ‖r‖ → Function.Bijective (r • (1 : Module.End ℂ U) - d))
    (hg : ∀ r : ℂ, ‖r‖ ≤ 1 → Function.Bijective (r • (1 : Module.End ℂ V) - g))
    (a b : ℂ) (hab : ∀ z : ℂ, ‖z‖ < 1 → ‖b + a*z‖ < ‖a + b*z‖)
    (h : ∀ v, g (a • T v + b • T (d v)) = b • T v + a • T (d v)) :
    T = 0 := by
  suffices hker : ⊤ ≤ LinearMap.ker T by
    exact LinearMap.ker_eq_top.mp (top_unique hker)
  rw [← Module.End.iSup_maxGenEigenspace_eq_top d]
  apply iSup_le
  intro z v hv
  obtain ⟨k,hk⟩ := (Module.End.mem_maxGenEigenspace d z v).mp hv
  change T v = 0
  clear hv
  induction k generalizing v with
  | zero =>
    change v = 0 at hk
    rw [hk,map_zero]
  | succ k ih =>
    rw [pow_succ,Module.End.mul_apply] at hk
    by_cases hz : 1 ≤ ‖z‖
    · have hinj : Function.Injective (d - z • (1 : Module.End ℂ U)) := by
        rw [← neg_sub]
        exact (show Function.Injective (fun u : U => -u) from neg_injective).comp (hd z hz).1
      have hpow := hinj.iterate k
      rw [← Module.End.coe_pow] at hpow
      have he := hinj (hpow (hk.trans (map_zero _).symm) |>.trans (map_zero _).symm)
      rw [he,map_zero]
    have hi := ih hk
    simp only [LinearMap.sub_apply, LinearMap.smul_apply,Module.End.one_apply,map_sub,map_smul,
      sub_eq_zero] at hi
    have ht := h v
    rw [hi,smul_smul,smul_smul,← add_smul,← add_smul,map_smul] at ht
    have hl := hab z (lt_of_not_ge hz)
    have hn := lt_of_le_of_lt (norm_nonneg _) hl
    have hm : ‖(b+a*z)/(a+b*z)‖ ≤ 1 := by
      rw [norm_div, div_le_iff₀ hn,one_mul]
      exact hl.le
    apply (hg _ hm).1
    rw [map_zero,LinearMap.sub_apply,LinearMap.smul_apply,Module.End.one_apply,sub_eq_zero,
      div_eq_inv_mul,← smul_smul,← ht, inv_smul_smul₀ (norm_pos_iff.mp hn)]
end

lemma relate {W : Type} [AddCommGroup W] [Module ℂ W]
    (A B D G : Module.End ℂ W) (s t : ℂ)
    (ht : Function.Surjective (A + t • B))
    (hd : D.comp (A + t • B) = t • A + B)
    (hg : G.comp (A + s • B) = s • A + B) (w : W) :
    G ((1-s*t) • w + (s-t) • D w) = (s-t) • w + (1-s*t) • D w := by
  obtain ⟨u,rfl⟩ := ht w
  have he := LinearMap.congr_fun hd u
  rw [LinearMap.comp_apply] at he
  rw [he, show (1-s*t) • (A + t • B) u + (s-t) • (t • A + B) u =
      (1-t^2) • (A + s • B) u by simp only [LinearMap.add_apply,LinearMap.smul_apply]; module,
    map_smul, ← LinearMap.comp_apply,hg]
  simp only [LinearMap.add_apply, LinearMap.smul_apply]
  module


lemma innerIncluded {U V R S W : Type}
    [AddCommGroup U] [Module ℂ U] [FiniteDimensional ℂ U]
    [AddCommGroup V] [Module ℂ V] [AddCommGroup R] [Module ℂ R]
    [AddCommGroup S] [Module ℂ S] [AddCommGroup W] [Module ℂ W]
    (f : (U × V) ≃ₗ[ℂ] W) (k : (R × S) ≃ₗ[ℂ] W)
    (A B : Module.End ℂ W) (d : Module.End ℂ U) (g : Module.End ℂ V)
    (p : Module.End ℂ R) (q : Module.End ℂ S)
    (s t : ℝ) (hs : 0 ≤ s) (hs' : s < 1) (ht : 0 ≤ t) (ht' : t < 1)
    (h : Function.Surjective (A + (t : ℂ) • B))
    (hf : (f.conj (d.prodMap g)).comp (A + (t : ℂ) • B) = (t : ℂ) • A + B)
    (hk : (k.conj (p.prodMap q)).comp (A + (s : ℂ) • B) = (s : ℂ) • A + B)
    (hd : ∀ r : ℂ, 1 ≤ ‖r‖ → Function.Bijective (r • (1 : Module.End ℂ U) - d))
    (hq : ∀ r : ℂ, ‖r‖ ≤ 1 → Function.Bijective (r • (1 : Module.End ℂ S) - q))
    (v : U) : k ((k.symm (f (v,0))).1,0) = f (v,0) := by
  let T := (LinearMap.snd ℂ R S).comp (k.symm.toLinearMap.comp
    (f.toLinearMap.comp (LinearMap.inl ℂ U V)))
  have he : T = 0 := by
    refine noCross d q T hd hq _ _ (diskRatio s t hs hs' ht ht') ?_
    intro u
    have hh := relate A B _ _ s t h hf hk (f (u,0))
    simp only [LinearEquiv.conj_apply_apply, LinearEquiv.symm_apply_apply,
      LinearMap.prodMap_apply,map_zero] at hh
    have hr := congrArg k.symm hh
    rw [LinearEquiv.symm_apply_apply,map_add,map_smul,map_smul,map_add,map_smul,map_smul] at hr
    exact congrArg Prod.snd hr
  have hv : (k.symm (f (v,0))).2 = 0 := LinearMap.congr_fun he v
  rw [← hv,Prod.mk.eta,LinearEquiv.apply_symm_apply]


def compose {A B C : PlaneBundle ℂ X} (b : B.Hom C) (a : A.Hom B) : A.Hom C where
  linear x := (b.linear x).comp (a.linear x)
  continuous := hom_cont b A.proj (fun p => a.linear (A.proj p) (A.vector p)) a.continuous

theorem unique : uniqueType.{u} := by
  rintro X _ _ _ E P R L ⟨t,Q,e,d,g,ht,⟨i,p,hp⟩,hf,hd,hg⟩
    ⟨s,S,l,m,n,hs,⟨j,q,hq⟩,hk,hm,hn⟩
  refine ⟨⟨compose q i, compose p j, ?_, ?_⟩⟩
  · intro x v
    change p.linear x (j.linear x (q.linear x (i.linear x v))) = v
    rw [(hp x).1,(hq x).2,(hq x).1]
    have hi := innerIncluded ((coords P Q x).trans (fiberIso e x))
      ((coords R S x).trans (fiberIso l x)) (L.a.linear x) (L.b.linear x)
      (d.linear x) (g.linear x) (m.linear x) (n.linear x) s t hs.1 hs.2.1 ht.1 ht.2.1
      (ht.2.2 t ⟨le_rfl,ht.2.1.le⟩ x).2 (hf x) (hk x) (hd x) (hn x) v
    rw [hi,(hp x).2,LinearEquiv.symm_apply_apply]
  · intro x v
    change q.linear x (i.linear x (p.linear x (j.linear x v))) = v
    rw [(hq x).1,(hp x).2,(hp x).1]
    have hi := innerIncluded ((coords R S x).trans (fiberIso l x))
      ((coords P Q x).trans (fiberIso e x)) (L.a.linear x) (L.b.linear x)
      (m.linear x) (n.linear x) (d.linear x) (g.linear x) t s ht.1 ht.2.1 hs.1 hs.2.1
      (hs.2.2 s ⟨le_rfl,hs.2.1.le⟩ x).2 (hk x) (hf x) (hm x) (hg x) v
    rw [hi,(hq x).2,LinearEquiv.symm_apply_apply]

open unitInterval
variable {E P R : PlaneBundle ℂ X}

section
variable {W : Type} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    (D : Module.End ℂ W)

/-! ### Generalized eigenspaces and the normalized pencil -/

def spectral (S : Set ℂ) : Submodule ℂ W := ⨆ z ∈ S, D.maxGenEigenspace z

lemma spectralCompl (S : Set ℂ) : IsCompl (spectral D S) (spectral D Sᶜ) := by
  refine ⟨D.independent_maxGenEigenspace.disjoint_biSup_biSup disjoint_compl_right,?_⟩
  rw [codisjoint_iff]
  apply top_unique
  rw [← D.iSup_maxGenEigenspace_eq_top]
  apply iSup_le
  intro z
  by_cases h : z ∈ S
  · exact le_sup_of_le_left (le_iSup₂_of_le z h le_rfl)
  · exact le_sup_of_le_right (le_iSup₂_of_le z (show z ∈ Sᶜ from h) le_rfl)

omit [FiniteDimensional ℂ W] in
lemma spectralStable (S : Set ℂ) : ∀ v ∈ spectral D S, D v ∈ spectral D S := by
  change spectral D S ≤ (spectral D S).comap D
  apply iSup₂_le
  intro z hz v hv
  exact (show D.maxGenEigenspace z ≤ spectral D S from le_iSup₂_of_le z hz le_rfl)
    (Module.End.mapsTo_maxGenEigenspace_of_comm (Commute.refl D) z hv)

def block (S : Set ℂ) : Module.End ℂ (spectral D S) := D.restrict (spectralStable D S)

lemma blockRegular (S : Set ℂ) (z : ℂ)
    (hz : z ∉ S ∨ Function.Injective (z • (1 : Module.End ℂ W) - D)) :
    Function.Bijective (z • (1 : Module.End ℂ (spectral D S)) - block D S) := by
  suffices h : Function.Injective (z • (1 : Module.End ℂ (spectral D S)) - block D S) from
    ⟨h,LinearMap.injective_iff_surjective.mp h⟩
  apply LinearMap.ker_eq_bot.mp
  rw [LinearMap.ker_eq_bot']
  intro v hv
  have e : z • v.val - D v.val = 0 := congrArg Subtype.val hv
  apply Subtype.ext
  change v.val = 0
  rcases hz with hz|hz
  · exact (Submodule.disjoint_def.mp (D.independent_maxGenEigenspace.disjoint_biSup hz))
      (v.val) (Module.End.eigenspace_le_maxGenEigenspace
        (Module.End.mem_eigenspace_iff.mpr (sub_eq_zero.mp e).symm)) v.property
  · exact hz (e.trans (map_zero (z • (1 : Module.End ℂ W) - D)).symm)

def diskSet : Set ℂ := {z | ‖z‖ < 1}

lemma blockDiagonal (S : Set ℂ) :
    (Submodule.prodEquivOfIsCompl _ _ (spectralCompl D S)).conj
      ((block D S).prodMap (block D Sᶜ)) = D := by
  let f := Submodule.prodEquivOfIsCompl _ _ (spectralCompl D S)
  ext w
  obtain ⟨⟨u,v⟩,rfl⟩ := f.surjective w
  change f.conj _ (f (u,v)) = _
  rw [LinearEquiv.conj_apply_apply, LinearEquiv.symm_apply_apply]
  exact (map_add D (u : W) (v : W)).symm

lemma blockBounds (h : ∀ w : Circle, Function.Bijective
    ((w : ℂ) • (1 : Module.End ℂ W) + D)) :
    (∀ z : ℂ, 1 ≤ ‖z‖ → Function.Bijective
      (z • (1 : Module.End ℂ (spectral D diskSet)) - block D diskSet)) ∧
    (∀ z : ℂ, ‖z‖ ≤ 1 → Function.Bijective
      (z • (1 : Module.End ℂ (spectral D diskSetᶜ)) - block D diskSetᶜ)) := by
  refine ⟨fun z hz => blockRegular D _ z (.inl (not_lt.mpr hz)),?_⟩
  intro z hz
  apply blockRegular
  rcases hz.eq_or_lt with he|he
  · right
    let w : Circle := ⟨-z,mem_sphere_zero_iff_norm.mpr ((norm_neg _).trans he)⟩
    have hi := scale_bijective (-1) (by norm_num) _ (h w)
    change Function.Bijective ((-1 : ℂ) • ((-z) • (1 : Module.End ℂ W) + D)) at hi
    rw [neg_one_smul,neg_smul,neg_add,neg_neg,← sub_eq_add_neg] at hi
    exact hi.1
  · exact Or.inl (fun hn => hn he)
end

def normal (L : Data E) (t : ℝ) (ht : Good L t) (x : X) : Module.End ℂ (E.Fiber x) :=
  let a : Module.End ℂ (E.Fiber x) := L.a.linear x
  let b : Module.End ℂ (E.Fiber x) := L.b.linear x
  let e := LinearEquiv.ofBijective (lead L t x) (ht.2.2 t ⟨le_rfl,ht.2.1.le⟩ x)
  ((t : ℂ) • a + b).comp e.symm.toLinearMap

lemma normalEq (L : Data E) (t : ℝ) (ht : Good L t) (x : X) :
    (normal L t ht x).comp (lead L t x) = (t : ℂ) • L.a.linear x + L.b.linear x := by
  let e := LinearEquiv.ofBijective (lead L t x) (ht.2.2 t ⟨le_rfl,ht.2.1.le⟩ x)
  let a : Module.End ℂ (E.Fiber x) := L.a.linear x
  let b : Module.End ℂ (E.Fiber x) := L.b.linear x
  ext v
  change ((t : ℂ) • a + b) (e.symm (e v)) = ((t : ℂ) • a + b) v
  rw [LinearEquiv.symm_apply_apply]

lemma normalRegular (L : Data E) (t : ℝ) (ht : Good L t) (x : X) (w : Circle) :
    Function.Bijective ((w : ℂ) • (1 : Module.End ℂ (E.Fiber x)) + normal L t ht x) := by
  let e := LinearEquiv.ofBijective (lead L t x) (ht.2.2 t ⟨le_rfl,ht.2.1.le⟩ x)
  let a : Module.End ℂ (E.Fiber x) := L.a.linear x
  let b : Module.End ℂ (E.Fiber x) := L.b.linear x
  have he : (w : ℂ) • (1 : Module.End ℂ (E.Fiber x)) + normal L t ht x =
      ((w : ℂ) • (a + (t : ℂ) • b) + ((t : ℂ) • a + b)).comp e.symm.toLinearMap := by
    ext v
    change (w : ℂ) • v + ((t : ℂ) • a + b) (e.symm v) =
      (w : ℂ) • e (e.symm v) + ((t : ℂ) • a + b) (e.symm v)
    rw [LinearEquiv.apply_symm_apply]
  rw [he]
  exact (transform a b (L.regular x) t ht.1 ht.2.1 w).comp e.symm.bijective

lemma normalBounds (L : Data E) (t : ℝ) (ht : Good L t) (x : X) :
    let D := normal L t ht x
    (∀ z : ℂ, 1 ≤ ‖z‖ → Function.Bijective
      (z • (1 : Module.End ℂ (spectral D diskSet)) - block D diskSet)) ∧
    (∀ z : ℂ, ‖z‖ ≤ 1 → Function.Bijective
      (z • (1 : Module.End ℂ (spectral D diskSetᶜ)) - block D diskSetᶜ)) :=
  blockBounds _ (normalRegular L t ht x)


section
open Real
variable {W Y : Type} [AddCommGroup W] [Module ℂ W]
  [NormedAddCommGroup Y] [NormedSpace ℂ Y] [CompleteSpace Y]

/-! ### Evaluation of the resolvent average by holomorphic extension -/

def ExtendsDisk (f : ℂ → Y) (y : Y) : Prop :=
  ∃ g : ℂ → Y, (∀ z : ℂ, ‖z‖ ≤ 1 → DifferentiableAt ℂ g z) ∧
    (∀ z : ℂ, ‖z‖ = 1 → f z = g z) ∧ g 0 = y

lemma ExtendsDisk.mean {f : ℂ → Y} {y : Y} (h : ExtendsDisk f y) :
    circleAverage f 0 1 = y := by
  obtain ⟨g,hg,hfg,h0⟩ := h
  have hc : DifferentiableOn ℂ g (closure (ball 0 |(1 : ℝ)|)) := by
    intro z hz
    exact (hg z (by simpa using (closure_ball_subset_closedBall hz))).differentiableWithinAt
  exact (circleAverage_congr_sphere (f₂ := g) (fun z hz => hfg z (by simpa using hz))).trans
    (hc.diffContOnCl.circleAverage.trans h0)

omit [CompleteSpace Y] in
lemma extendSpectral (D : Module.End ℂ W) (S : Set ℂ) (j : W →ₗ[ℂ] Y) (R : ℂ → W →ₗ[ℂ] Y)
    (a b : ℂ → ℂ) (ha : Differentiable ℂ a) (hb : Differentiable ℂ b)
    (h : ∀ z : ℂ, ‖z‖ = 1 → ∀ v, R z (a z • v - b z • D v) = a z • j v)
    (hn : ∀ r ∈ S, ∀ z : ℂ, ‖z‖ ≤ 1 → a z - b z * r ≠ 0)
    (c : ℂ) (hc : (a 0 = 0 ∧ c = 0) ∨ (b 0 = 0 ∧ c = 1))
    (v : W) (hv : v ∈ spectral D S) : ExtendsDisk (fun z => R z v) (c • j v) := by
  let M := fun x => ExtendsDisk (fun z => R z x) (c • j x)
  have zero : M 0 := by
    exact ⟨fun _ => 0,fun _ _ => differentiableAt_const _,fun z _ => map_zero _,by simp⟩
  have add : ∀ x y, M x → M y → M (x+y) := by
    rintro x y ⟨f,hf,hf',hf0⟩ ⟨g,hg,hg',hg0⟩
    exact ⟨fun z => f z + g z,fun z hz => (hf z hz).add (hg z hz),
      fun z hz => (map_add (R z) x y).trans (congrArg₂ (· + ·) (hf' z hz) (hg' z hz)),by dsimp only; rw [hf0,hg0,map_add,smul_add]⟩
  refine Submodule.iSup_induction _ (motive := M) hv (fun r x hx =>
    Submodule.iSup_induction _ (motive := M) hx ?_ zero add) zero add
  intro hr u hu
  obtain ⟨k,hk⟩ := (Module.End.mem_maxGenEigenspace D r u).mp hu
  clear hu
  induction k generalizing u with
  | zero =>
    change u = 0 at hk
    exact hk.symm ▸ zero
  | succ k ih =>
    rw [pow_succ,Module.End.mul_apply] at hk
    obtain ⟨f,hf,hf',hf0⟩ := ih _ hk
    refine ⟨fun z => (a z - b z*r)⁻¹ • (a z • j u + b z • f z),?_,?_,?_⟩
    · intro z hz
      exact (((ha z).sub ((hb z).mul_const r)).inv (hn r hr z hz)).smul
        (((ha z).smul (differentiableAt_const _)).add ((hb z).smul (hf z hz)))
    · intro z hz
      dsimp only
      rw [← hf' z hz, eq_inv_smul_iff₀ (hn r hr z hz.le), ← h z hz u]
      simp only [LinearMap.sub_apply,LinearMap.smul_apply,Module.End.one_apply,map_sub,map_smul]
      module
    · dsimp only
      rw [hf0]
      rcases hc with ⟨ha0,rfl⟩|⟨hb0,rfl⟩
      · simp [ha0]
      · have h0 := hn r hr 0 (by simp)
        simp only [hb0,zero_mul,sub_zero] at h0
        simp [hb0,inv_smul_smul₀ h0]
end


section
open Real
variable {W Y : Type} [AddCommGroup W] [Module ℂ W]
  [NormedAddCommGroup Y] [NormedSpace ℂ Y] [CompleteSpace Y]

/-- R(z) = j ∘ z(z-D)⁻¹. Inversion on the unit circle moves the inner
block's poles outside the disk. -/
lemma resolventInner (D : Module.End ℂ W) (j : W →ₗ[ℂ] Y) (R : ℂ → W →ₗ[ℂ] Y)
    (h : ∀ z : ℂ, ‖z‖ = 1 → ∀ v, R z (z • v - D v) = z • j v)
    (v : W) (hv : v ∈ spectral D diskSet) :
    circleAverage (fun z => R z v) 0 1 = j v := by
  rw [← circleAverage_zero_one_congr_inv]
  have he := extendSpectral D diskSet j (fun z => R z⁻¹) (fun _ => 1) id
    (differentiable_const _) differentiable_id
  have hc : ∀ z : ℂ, ‖z‖ = 1 → ∀ u, R z⁻¹ ((1 : ℂ) • u - z • D u) = (1 : ℂ) • j u := by
    intro z hz u
    have hn : z ≠ 0 := norm_ne_zero_iff.mp (by rw [hz]; norm_num)
    have hr := congrArg (fun y => z • y) (h z⁻¹ (by simp [hz]) u)
    rw [← map_smul, smul_sub,smul_inv_smul₀ hn,smul_inv_smul₀ hn] at hr
    simpa only [one_smul] using hr
  have hn : ∀ r ∈ diskSet, ∀ z : ℂ, ‖z‖ ≤ 1 → 1 - z*r ≠ 0 := by
    intro r hr z hz heq
    have hlt : ‖z*r‖ < 1 := by
      rw [norm_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) hz) hr
    rw [← sub_eq_zero.mp heq,norm_one] at hlt
    exact lt_irrefl _ hlt
  exact (he hc hn 1 (.inr ⟨rfl,rfl⟩) v hv).mean.trans (one_smul _ _)

lemma resolventOuter (D : Module.End ℂ W) (j : W →ₗ[ℂ] Y) (R : ℂ → W →ₗ[ℂ] Y)
    (h : ∀ z : ℂ, ‖z‖ = 1 → ∀ v, R z (z • v - D v) = z • j v)
    (hinj : ∀ z : ℂ, ‖z‖ = 1 → Function.Injective (z • (1 : Module.End ℂ W) - D))
    (v : W) (hv : v ∈ spectral D diskSetᶜ) :
    circleAverage (fun z => R z v) 0 1 = 0 := by
  have hs : spectral D diskSetᶜ ≤ spectral D {z | 1 < ‖z‖} := by
    refine iSup₂_le fun z hz => ?_
    rcases (not_lt.mp (show ¬ ‖z‖ < 1 from hz)).eq_or_lt with he|he
    · intro u hu
      obtain ⟨k,hk⟩ := (Module.End.mem_maxGenEigenspace D z u).mp hu
      have hi : Function.Injective (D - z • (1 : Module.End ℂ W)) := by
        rw [← neg_sub]
        exact (show Function.Injective (fun w : W => -w) from neg_injective).comp (hinj z he.symm)
      have hpow := hi.iterate k
      rw [← Module.End.coe_pow] at hpow
      rw [hpow (hk.trans (map_zero _).symm)]
      exact zero_mem _
    · exact le_iSup₂_of_le z (show z ∈ {z | 1 < ‖z‖} from he) le_rfl
  have he := extendSpectral D {z | 1 < ‖z‖} j R id (fun _ => 1) differentiable_id
    (differentiable_const _) (by simpa using h)
  have hn : ∀ r ∈ {z : ℂ | 1 < ‖z‖}, ∀ z : ℂ, ‖z‖ ≤ 1 → z - 1*r ≠ 0 := by
    intro r hr z hz
    rw [one_mul,sub_ne_zero]
    exact ne_of_apply_ne norm (lt_of_le_of_lt hz hr).ne
  exact (he hn 0 (.inl ⟨rfl,rfl⟩) v (hs hv)).mean.trans (zero_smul _ _)
end


section
variable {W V : Type} [AddCommGroup W] [Module ℂ W] [NormedAddCommGroup V]
    [NormedSpace ℂ V] [FiniteDimensional ℂ V] [CompleteSpace V]

/-! ### Continuity of the projection using finite-dimensional ambient operators -/

def ambientMap (i : W →ₗ[ℂ] V) (r : V →ₗ[ℂ] W) (a : Module.End ℂ W) : V →L[ℂ] V :=
  (i.comp (a.comp r) + (LinearMap.id - i.comp r)).toContinuousLinearMap

omit [CompleteSpace V] in
lemma ambientApply (i : W →ₗ[ℂ] V) (r : V →ₗ[ℂ] W) (a : Module.End ℂ W) (v : V) :
    ambientMap i r a v = i (a (r v)) + (v - i (r v)) := rfl

lemma ambientUnit (i : W →ₗ[ℂ] V) (r : V →ₗ[ℂ] W) (hi : ∀ v, r (i v) = v)
    (a : Module.End ℂ W) (ha : Function.Bijective a) : IsUnit (ambientMap i r a) := by
  rw [ContinuousLinearMap.isUnit_iff_bijective]
  let A := (ambientMap i r a).toLinearMap
  suffices h : Function.Injective A from ⟨h,LinearMap.injective_iff_surjective.mp h⟩
  apply LinearMap.ker_eq_bot.mp
  rw [LinearMap.ker_eq_bot']
  intro v hv
  change ambientMap i r a v = 0 at hv
  rw [ambientApply] at hv
  have hh := congrArg r hv
  simp only [map_add, map_sub, hi, sub_self,add_zero,map_zero] at hh
  have hr := ha.1 (hh.trans (map_zero a).symm)
  simpa only [hr,map_zero,sub_zero,zero_add] using hv

lemma ambientInv (i : W →ₗ[ℂ] V) (r : V →ₗ[ℂ] W) (hi : ∀ v, r (i v) = v)
    (a : Module.End ℂ W) (ha : Function.Bijective a) (v : W) :
    Ring.inverse (ambientMap i r a) (i (a v)) = i v := by
  have he : ambientMap i r a (i v) = i (a v) := by rw [ambientApply,hi,sub_self,add_zero]
  rw [← he, ← mul_apply_eq_comp, Ring.inverse_mul_cancel _ (ambientUnit i r hi a ha)]
  rfl
end

lemma continuousInv {Z : Type*} [TopologicalSpace Z] {V : Type} [NormedAddCommGroup V]
    [NormedSpace ℂ V] [FiniteDimensional ℂ V] [CompleteSpace V]
    (A : Z → V →L[ℂ] V) (ha : ∀ z, IsUnit (A z))
    (h : ∀ v, Continuous (fun z => A z v)) :
    Continuous (fun z => Ring.inverse (A z)) := by
  have hc : Continuous A := continuous_clm_apply.mpr h
  apply continuous_iff_continuousAt.mpr
  intro z
  have he : ContinuousAt Ring.inverse (A z) := by
    obtain ⟨u,hu⟩ := ha z
    rw [← hu]
    exact NormedRing.inverse_continuousAt u
  exact he.comp hc.continuousAt

section
variable {N : ℕ}
abbrev Std (N : ℕ) := Fin N → ℂ
structure Embedding (E : PlaneBundle ℂ X) (N : ℕ) where
  i : ∀ x, E.Fiber x →ₗ[ℂ] Std N
  r : ∀ x, Std N →ₗ[ℂ] E.Fiber x
  left : ∀ x v, r x (i x v) = v
  ci : Continuous (fun p : E.Total => i (E.proj p) (E.vector p))
  cr : Continuous (fun p : X × Std N => E.point p.1 (r p.1 p.2))

variable (J : Embedding E N)
def represented (a : E.Hom E) (x : X) : Std N →L[ℂ] Std N :=
  ((J.i x).comp ((a.linear x).comp (J.r x))).toContinuousLinearMap

lemma represented_cont (a : E.Hom E) : Continuous (represented J a) := by
  apply continuous_clm_apply.mpr
  intro v
  exact J.ci.comp (hom_cont a id (fun x => J.r x v)
    (J.cr.comp (continuous_id.prodMk continuous_const)))

def ambientNormal (L : Data E) (t : ℝ) (x : X) : Std N →L[ℂ] Std N :=
  ( (t : ℂ) • represented J L.a x + represented J L.b x) *
    Ring.inverse (ambientMap (J.i x) (J.r x) (lead L t x))

lemma ambientNormal_eq (L : Data E) (t : ℝ) (ht : Good L t) (x : X) (v : E.Fiber x) :
    ambientNormal J L t x (J.i x v) = J.i x (normal L t ht x v) := by
  have hb := ht.2.2 t ⟨le_rfl,ht.2.1.le⟩ x
  obtain ⟨u,rfl⟩ := hb.2 v
  have he := LinearMap.congr_fun (normalEq L t ht x) u
  rw [LinearMap.comp_apply] at he
  rw [he,ambientNormal,mul_apply_eq_comp,ambientInv _ _ (J.left x) _ hb]
  let a : Module.End ℂ (E.Fiber x) := L.a.linear x
  let b : Module.End ℂ (E.Fiber x) := L.b.linear x
  change (t : ℂ) • J.i x (a (J.r x (J.i x u))) + J.i x (b (J.r x (J.i x u))) =
    J.i x ((t : ℂ) • a u + b u)
  rw [J.left,map_add,map_smul]

lemma ambientNormal_cont (L : Data E) (t : ℝ) (ht : Good L t) :
    Continuous (ambientNormal J L t) := by
  have ca := represented_cont J L.a
  have cb := represented_cont J L.b
  unfold ambientNormal
  refine Continuous.mul (Continuous.add (Continuous.smul (continuous_const (y := (t : ℂ))) ca) cb) ?_
  apply continuousInv _ (fun x => ambientUnit _ _ (J.left x) _ (ht.2.2 t ⟨le_rfl,ht.2.1.le⟩ x))
  intro v
  have ce (x : X) : ambientMap (J.i x) (J.r x) (lead L t x) v =
      represented J L.a x v + (t : ℂ) • represented J L.b x v + (v - J.i x (J.r x v)) := by
    let a : Module.End ℂ (E.Fiber x) := L.a.linear x
    let b : Module.End ℂ (E.Fiber x) := L.b.linear x
    rw [ambientApply]
    change J.i x (a (J.r x v) + (t : ℂ) • b (J.r x v)) + _ = _
    rw [map_add,map_smul]
    rfl
  simp_rw [ce]
  exact ((continuous_clm_apply.mp ca v).add ((continuous_const (y := (t : ℂ))).smul
    (continuous_clm_apply.mp cb v))).add
      ((continuous_const (y := v)).sub (J.ci.comp (J.cr.comp (continuous_id.prodMk (continuous_const (y := v))))))
end

section
variable {N : ℕ} (J : Embedding E N) (L : Data E) (t : ℝ) (ht : Good L t)
def denom (x : X) (z : ℂ) : Module.End ℂ (E.Fiber x) :=
  z • (1 : Module.End ℂ (E.Fiber x)) - normal L t ht x

lemma denomBij (x : X) (z : ℂ) (hz : ‖z‖ = 1) :
    Function.Bijective (denom L t ht x z) := by
  let w : Circle := ⟨-z,mem_sphere_zero_iff_norm.mpr ((norm_neg _).trans hz)⟩
  have hi := scale_bijective (-1) (by norm_num) _ (normalRegular L t ht x w)
  change Function.Bijective ((-1 : ℂ) • ((-z) • (1 : Module.End ℂ (E.Fiber x)) +
    normal L t ht x)) at hi
  rw [neg_one_smul,neg_smul,neg_add,neg_neg,← sub_eq_add_neg] at hi
  exact hi

def response (x : X) (z : ℂ) : E.Fiber x →ₗ[ℂ] Std N :=
  z • (Ring.inverse (ambientMap (J.i x) (J.r x) (denom L t ht x z))).toLinearMap.comp (J.i x)

lemma responseEq (x : X) (z : ℂ) (hz : ‖z‖ = 1) (v : E.Fiber x) :
    response J L t ht x z (z • v - normal L t ht x v) = z • J.i x v :=
  congrArg (fun u => z • u) (ambientInv _ _ (J.left x) _ (denomBij L t ht x z hz) v)

lemma responseCont :
    Continuous (fun p : E.Total × Circle => response J L t ht (E.proj p.1) p.2 (E.vector p.1)) := by
  let A := fun p : X × Circle =>
    ambientMap (J.i p.1) (J.r p.1) (denom L t ht p.1 p.2)
  have hc : Continuous (fun p => Ring.inverse (A p)) := by
    apply continuousInv A (fun p => ambientUnit _ _ (J.left p.1) _ (denomBij L t ht _ _ p.2.norm_coe))
    intro v
    have ci : Continuous (fun p : X × Circle => J.i p.1 (J.r p.1 v)) :=
      J.ci.comp (J.cr.comp (continuous_fst.prodMk (continuous_const (y := v))))
    have cz : Continuous (fun p : X × Circle => (p.2 : ℂ)) := continuous_subtype_val.comp continuous_snd
    have cd := (ambientNormal_cont J L t ht).comp (continuous_fst (Y := Circle))
    apply (((cz.smul ci).sub (cd.clm_apply ci)).add (continuous_const.sub ci)).congr
    intro p
    unfold A
    rw [ambientApply]
    change (p.2 : ℂ) • J.i p.1 (J.r p.1 v) -
      ambientNormal J L t p.1 (J.i p.1 (J.r p.1 v)) + (v - J.i p.1 (J.r p.1 v)) =
      J.i p.1 ((p.2 : ℂ) • J.r p.1 v - normal L t ht p.1 (J.r p.1 v)) + _
    rw [map_sub,map_smul,ambientNormal_eq J L t ht]
  exact (continuous_subtype_val.comp continuous_snd).smul
    ((hc.comp (((proj_cont E).comp continuous_fst).prodMk continuous_snd)).clm_apply
      (J.ci.comp continuous_fst))
end

open Real
section
variable {N : ℕ} (J : Embedding E N) (L : Data E) (t : ℝ) (ht : Good L t)

def projector (x : X) : Module.End ℂ (E.Fiber x) :=
  Submodule.projection _ _ (spectralCompl (normal L t ht x) diskSet)

lemma responseIntegrable (x : X) (v : E.Fiber x) :
    CircleIntegrable (fun z => response J L t ht x z v) 0 1 := by
  apply ContinuousOn.circleIntegrable zero_le_one
  rw [continuousOn_iff_continuous_domRestrict]
  exact (responseCont J L t ht).comp
    ((continuous_const (y := E.point x v)).prodMk (continuous_id (X := Circle)))

lemma projectionFormula (x : X) (v : E.Fiber x) :
    circleAverage (fun z => response J L t ht x z v) 0 1 = J.i x (projector L t ht x v) := by
  let D := normal L t ht x
  let f := Submodule.prodEquivOfIsCompl _ _ (spectralCompl D diskSet)
  obtain ⟨⟨u,w⟩,rfl⟩ := f.surjective v
  have hp : projector L t ht x (f (u,w)) = u.val := by
    change (f.symm (f (u,w))).1.val = _
    rw [LinearEquiv.symm_apply_apply]
  rw [hp]
  change circleAverage (fun z => response J L t ht x z (u.val + w.val)) 0 1 = _
  simp_rw [map_add]
  rw [circleAverage_fun_add (responseIntegrable J L t ht x u) (responseIntegrable J L t ht x w),
    resolventInner D _ _ (responseEq J L t ht x) _ u.property,
    resolventOuter D _ _ (responseEq J L t ht x) (fun z hz => (denomBij L t ht x z hz).1) _ w.property,
    add_zero]

include J in
lemma projectionContinuous :
    Continuous (fun p : E.Total => E.point (E.proj p) (projector L t ht (E.proj p) (E.vector p))) := by
  have h : Continuous (fun p : E.Total =>
      circleAverage (fun z => response J L t ht (E.proj p) z (E.vector p)) 0 1) := by
    refine (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (μ := MeasureTheory.volume) (f := fun (p : E.Total) s => response J L t ht (E.proj p)
        (circleMap 0 1 s) (E.vector p)) ?_ 0 (2 * π)).const_smul ((2 * π)⁻¹)
    let w : ℝ → Circle := fun s => ⟨circleMap 0 1 s,mem_sphere_zero_iff_norm.mpr (by simp)⟩
    have cw : Continuous w := by unfold w; fun_prop
    exact (responseCont J L t ht).comp (continuous_fst.prodMk (cw.comp continuous_snd))
  simp_rw [projectionFormula] at h
  have he := J.cr.comp ((proj_cont E).prodMk h)
  simp only [Function.comp_def,J.left] at he
  exact he
end

open JointTopology JointTopology.Bundles
section
variable {N : ℕ}
lemma localFrames (A : X → Module.End ℂ (Std N))
    (hc : ∀ v, Continuous (fun x => A x v))
    (hi : ∀ x v, A x (A x v) = A x v) :
    Projection.Subbundle (VBundle.trivial ℂ X N) (fun x => LinearMap.range (A x)) := by
  let B := fun x => LinearMap.toMatrix' (A x)
  have hb : Continuous B := by
    apply continuous_matrix
    intro i j
    exact (continuous_apply i).comp (hc (Pi.single j 1))
  have he : (fun x => (B x).mulVecLin) = A := by
    funext x
    exact Matrix.toLin'_toMatrix' _
  rw [← he]
  exact (Complement.splits ⟨B,hb⟩ (by
    change ∀ x v, (B x).mulVecLin ((B x).mulVecLin v) = (B x).mulVecLin v
    have hx (x) : (B x).mulVecLin = A x := congrFun he x
    simp_rw [hx]
    exact hi)).1

variable (J : Embedding E N)
lemma projectedFrames (P Q : ∀ x, Submodule ℂ (E.Fiber x)) (h : ∀ x, IsCompl (P x) (Q x))
    (hc : ∀ v : Std N, Continuous (fun x =>
      J.i x ((P x).projection (Q x) (h x) (J.r x v)))) :
    Projection.Subbundle (VBundle.trivial ℂ X N) (fun x => (P x).map (J.i x)) := by
  let A := fun x => (J.i x).comp (((P x).projection (Q x) (h x)).comp (J.r x))
  have he (x) : (P x).map (J.i x) = LinearMap.range (A x) := by
    ext v
    constructor
    · rintro ⟨w,hw,rfl⟩
      refine ⟨J.i x w,?_⟩
      simp only [A, LinearMap.comp_apply,J.left,Submodule.projection_apply_of_mem_left _ hw]
    · rintro ⟨w,rfl⟩
      exact ⟨_,Submodule.projection_apply_mem (h x) (J.r x w),rfl⟩
  refine (congrArg (Projection.Subbundle (VBundle.trivial ℂ X N)) (funext he)).mpr ?_
  apply localFrames A hc
  intro x v
  simp only [A,LinearMap.comp_apply,J.left]
  exact congrArg (J.i x) (Submodule.projection_apply_of_mem_left _
    (Submodule.projection_apply_mem _ _))

lemma spectralFrames (L : Data E) (t : ℝ) (ht : Good L t) :
    let D := normal L t ht
    Projection.Subbundle (VBundle.trivial ℂ X N)
      (fun x => (spectral (D x) diskSet).map (J.i x)) ∧
    Projection.Subbundle (VBundle.trivial ℂ X N)
      (fun x => (spectral (D x) diskSetᶜ).map (J.i x)) := by
  let D := normal L t ht
  have hc (v : Std N) : Continuous (fun x => J.i x (projector L t ht x (J.r x v))) :=
    J.ci.comp ((projectionContinuous J L t ht).comp
      (J.cr.comp (continuous_id.prodMk (continuous_const (y := v)))))
  refine ⟨projectedFrames J _ _ (fun x => spectralCompl (D x) diskSet) hc,
    projectedFrames J _ _ (fun x => (spectralCompl (D x) diskSet).symm) ?_⟩
  intro v
  have hi : Continuous (fun x => J.i x (J.r x v)) :=
    J.ci.comp (J.cr.comp (continuous_id.prodMk (continuous_const (y := v))))
  apply (hi.sub (hc v)).congr
  intro x
  rw [Submodule.projection_eq_self_sub_projection,map_sub]
  rfl
end

theorem continuousSpectralProjection [T2Space X] [CompactSpace X]
    (L : Data E) (t : ℝ) (ht : Good L t) :
    ∃ p : E.Hom E, ∀ x, p.linear x = projector L t ht x := by
  obtain ⟨N,i,r,h,ci,cr⟩ := ambient E
  let J : Embedding E N := ⟨i,r,h,ci,cr⟩
  exact ⟨⟨projector L t ht, projectionContinuous J L t ht⟩,fun _ => rfl⟩


section
variable {A : Type} [NormedRing A] [CompleteSpace A]
/-! ### Transport of the embedded images along the cylinder -/

def intertwines (P Q : X → A) : Prop :=
  ∃ T : X → A, Continuous T ∧ (∀ x, IsUnit (T x)) ∧ ∀ x, Q x * T x = T x * P x

lemma intertwines.symm {P Q : X → A} (h : intertwines P Q) : intertwines Q P := by
  obtain ⟨T,c,u,e⟩ := h
  refine ⟨fun x => Ring.inverse (T x),?_,?_,?_⟩
  · apply continuous_iff_continuousAt.mpr
    intro x
    have hc : ContinuousAt Ring.inverse (T x) := by
      obtain ⟨v,hv⟩ := u x
      rw [← hv]
      exact NormedRing.inverse_continuousAt v
    exact hc.comp c.continuousAt
  · intro x
    obtain ⟨v,hv⟩ := u x
    dsimp only
    rw [← hv,Ring.inverse_unit]
    exact Units.isUnit _
  · intro x
    calc
      _ = Ring.inverse (T x) * (T x * P x) * Ring.inverse (T x) := by
        rw [← mul_assoc,Ring.inverse_mul_cancel _ (u x),one_mul]
      _ = _ := by rw [← e, mul_assoc, mul_assoc,Ring.mul_inverse_cancel _ (u x),mul_one]

omit [CompleteSpace A] in
lemma intertwines.trans {P Q R : X → A} (h : intertwines P Q) (k : intertwines Q R) :
    intertwines P R := by
  obtain ⟨T,c,u,e⟩ := h
  obtain ⟨U,d,v,f⟩ := k
  refine ⟨fun x => U x * T x,d.mul c,fun x => (v x).mul (u x),?_⟩
  intro x
  rw [← mul_assoc,f,mul_assoc,e,mul_assoc]

def link (p q : A) := q*p + (1-q)*(1-p)
omit [CompleteSpace A] in
lemma linkSelf (p : A) (hp : p*p=p) : link p p = 1 := by
  unfold link
  rw [hp,sub_mul,mul_sub p,one_mul,mul_one,hp]
  abel
omit [CompleteSpace A] in
lemma linkEq (p q : A) (hp : p*p=p) (hq : q*q=q) : q * link p q = link p q * p := by
  unfold link
  rw [mul_add, ← mul_assoc,hq,← mul_assoc, mul_sub q,mul_one,hq,sub_self,zero_mul,
    add_mul,mul_assoc,hp,mul_assoc,sub_mul (1 : A) p,one_mul,hp,sub_self,mul_zero]

lemma cylinderConjugate [CompactSpace X] (B : X × I → A) (c : Continuous B)
    (hb : ∀ y, B y * B y = B y) :
    intertwines (fun x => B (x,0)) (fun x => B (x,1)) := by
  let P := fun s : I => fun x : X => B (x,s)
  have localRel (s : I) : ∃ u : Set I, IsOpen u ∧ s ∈ u ∧ ∀ t ∈ u, intertwines (P s) (P t) := by
    let T : I × X → A := fun y => link (P s y.2) (P y.1 y.2)
    have ct : Continuous T := by unfold T link P; fun_prop
    obtain ⟨u,v,hu,_,hs,hv,h⟩ := generalized_tube_lemma (isCompact_singleton (x := s))
      (isCompact_univ (X := X)) (Units.isOpen.preimage ct) (by
        rintro ⟨t,x⟩ ⟨ht,_⟩
        obtain rfl : t = s := ht
        change IsUnit (link (P t x) (P t x))
        rw [linkSelf _ (hb _)]
        exact isUnit_one)
    exact ⟨u,hu,hs rfl,fun t ht => ⟨fun x => T (t,x),ct.comp (continuous_const.prodMk continuous_id),
      fun x => h (show (t,x) ∈ u ×ˢ v from ⟨ht,hv (mem_univ _)⟩),fun x => linkEq _ _ (hb _) (hb _)⟩⟩
  let S := {t | intertwines (P 0) (P t)}
  have hs : IsClopen S := by
    constructor
    swap
    · apply isOpen_iff_forall_mem_open.mpr
      intro t ht
      obtain ⟨u,hu,ht',h⟩ := localRel t
      exact ⟨u,fun y hy => intertwines.trans ht (h y hy),hu,ht'⟩
    · apply isOpen_compl_iff.mp
      apply isOpen_iff_forall_mem_open.mpr
      intro t ht
      obtain ⟨u,hu,ht',h⟩ := localRel t
      exact ⟨u,fun y hy he => ht (intertwines.trans he (h y hy).symm),hu,ht'⟩
  have h0 : (0 : I) ∈ S := ⟨fun _ => 1,continuous_const,fun _ => isUnit_one,fun x => by simp⟩
  exact (show (1 : I) ∈ S by rw [hs.eq_univ ⟨0,h0⟩]; trivial)
end

section
variable {N : ℕ}
abbrev Op (N : ℕ) := Std N →L[ℂ] Std N
def Realization (P : PlaneBundle ℂ X) (A : X → Op N) : Prop :=
  ∃ J : Embedding P N, (∀ x v, A x (J.i x v) = J.i x v) ∧
    ∀ x v, A x v = v → J.i x (J.r x v) = v

def via (J : Embedding P N) (K : Embedding R N) (T : X → Op N) (h : Continuous T) :
    P.Hom R where
  linear x := (K.r x).comp ((T x).toLinearMap.comp (J.i x))
  continuous := K.cr.comp ((proj_cont P).prodMk ((h.comp (proj_cont P)).clm_apply J.ci))

lemma isoFromRealization {A B : X → Op N} (hP : Realization P A)
    (hR : Realization R B) (h : intertwines A B) : Nonempty (P.Iso R) := by
  obtain ⟨J,hj,gj⟩ := hP
  obtain ⟨K,hk,gk⟩ := hR
  obtain ⟨T,c,u,e⟩ := h
  let U := fun x => Ring.inverse (T x)
  have cu : Continuous U := continuousInv T u (continuous_clm_apply.mp c)
  have l (x) (v : Std N) : U x (T x v) = v := by
    rw [← mul_apply_eq_comp,Ring.inverse_mul_cancel _ (u x)]
    rfl
  have r (x) (v : Std N) : T x (U x v) = v := by
    rw [← mul_apply_eq_comp,Ring.mul_inverse_cancel _ (u x)]
    rfl
  have ht (x) (v : Std N) : B x (T x v) = T x (A x v) :=
    DFunLike.congr_fun (e x) v
  refine ⟨⟨via J K T c,via K J U cu,?_,?_⟩⟩
  · intro x v
    change J.r x (U x (K.i x (K.r x (T x (J.i x v))))) = v
    rw [gk _ _ (by rw [ht,hj]),l,J.left]
  · intro x v
    change K.r x (T x (J.i x (J.r x (U x (K.i x v))))) = v
    have he : A x (U x (K.i x v)) = U x (K.i x v) := by
      apply (ContinuousLinearMap.isUnit_iff_bijective.mp (u x)).1
      rw [← ht,r,hk]
    rw [gj _ _ he,r,K.left]

variable (J : Embedding E N)
def embeddedProjection (L : Data E) (t : ℝ) (ht : Good L t) (x : X) : Op N :=
  ((J.i x).comp ((projector L t ht x).comp (J.r x))).toContinuousLinearMap

lemma embeddedProjection_cont (L : Data E) (t : ℝ) (ht : Good L t) :
    Continuous (embeddedProjection J L t ht) :=
  continuous_clm_apply.mpr fun v => J.ci.comp ((projectionContinuous J L t ht).comp
    (J.cr.comp (continuous_id.prodMk (continuous_const (y := v)))))

lemma embeddedProjection_idem (L : Data E) (t : ℝ) (ht : Good L t) (x : X) :
    embeddedProjection J L t ht x * embeddedProjection J L t ht x = embeddedProjection J L t ht x := by
  apply ContinuousLinearMap.ext
  intro v
  let p := projector L t ht x
  change J.i x (p (J.r x (J.i x (p (J.r x v))))) = J.i x (p (J.r x v))
  rw [J.left]
  exact congrArg (J.i x) (Submodule.projection_apply_of_mem_left _ (Submodule.projection_apply_mem _ _))
end

section
variable {N : ℕ}
def endpointEmbedding (J : Embedding (cyl E) N) (s : I) : Embedding E N where
  i x := J.i (x,s)
  r x := J.r (x,s)
  left x := J.left (x,s)
  ci := by
    have c := (proj_cont E).prodMk (continuous_const (y := s))
    exact J.ci.comp ((pull_cont E ContinuousMap.fst _ c E.vector).mpr (taut E))
  cr := by
    let f : X × Std N → X × I := fun p => (p.1,s)
    have c : Continuous f := continuous_fst.prodMk continuous_const
    exact (pull_cont E ContinuousMap.fst f c (fun p => J.r (f p) p.2)).mp
      (J.cr.comp (c.prodMk continuous_snd))

def embedPart (K : Embedding E N) (i : P.Hom E) (p : E.Hom P)
    (h : ∀ x v, p.linear x (i.linear x v) = v) : Embedding P N where
  i x := (K.i x).comp (i.linear x)
  r x := (p.linear x).comp (K.r x)
  left x v := by
    change p.linear x (K.r x (K.i x (i.linear x v))) = v
    erw [K.left,h]
  ci := K.ci.comp i.continuous
  cr := hom_cont p Prod.fst (fun v => K.r v.1 v.2) K.cr

lemma endpointRealization (J : Embedding (cyl E) N) (L : Data E) (H : Data (cyl E))
    (s : I) (hs : AtTime H s L) (r : ℝ) (hr : Good H r) (hL : Inner L P) :
    Realization P (fun x => embeddedProjection J H r hr (x,s)) := by
  obtain ⟨t,Q,e,d,g,ht,⟨i,p,hp⟩,hf,hd,hg⟩ := hL
  let K := endpointEmbedding J s
  let D := fun x => normal H r hr (x,s)
  let B := fun x => projector H r hr (x,s)
  have hpi (x) (v) : p.linear x (i.linear x v) = v := by
    erw [(hp x).1,(hp x).2,LinearEquiv.symm_apply_apply]
  let f := fun x => (coords P Q x).trans (fiberIso e x)
  let k := fun x => Submodule.prodEquivOfIsCompl _ _ (spectralCompl (D x) diskSet)
  have he (x) : ((k x).conj ((block (D x) diskSet).prodMap (block (D x) diskSetᶜ))).comp
      (lead L r x) = (r : ℂ) • L.a.linear x + L.b.linear x := by
    have hh := normalEq H r hr (x,s)
    erw [lead,(hs x).1,(hs x).2] at hh
    dsimp only [k]
    erw [blockDiagonal]
    exact hh
  refine ⟨embedPart K i p hpi,?_,?_⟩
  · intro x v
    change K.i x (B x (K.r x (K.i x (i.linear x v)))) = K.i x (i.linear x v)
    erw [K.left,(hp x).1]
    have h := innerIncluded (f x) (k x) (L.a.linear x) (L.b.linear x)
      (d.linear x) (g.linear x) (block (D x) diskSet) (block (D x) diskSetᶜ)
      r t hr.1 hr.2.1 ht.1 ht.2.1 (ht.2.2 t ⟨le_rfl,ht.2.1.le⟩ x).2
      (hf x) (he x) (hd x) (normalBounds H r hr (x,s)).2 v
    apply congrArg (K.i x)
    change ((k x).symm (f x (v,0))).1.val = f x (v,0)
    change ((k x).symm (f x (v,0))).1.val + (0 : (cyl E).Fiber (x,s)) = _ at h
    exact (add_zero _).symm.trans h
  · intro x v hv
    change K.i x (B x (K.r x v)) = v at hv
    change K.i x (i.linear x (p.linear x (K.r x v))) = v
    have hrx := (hr.2.2 r ⟨le_rfl,hr.2.1.le⟩ (x,s)).2
    erw [lead,(hs x).1,(hs x).2] at hrx
    let u := ((k x).symm (K.r x v)).1
    have h := innerIncluded (k x) (f x) (L.a.linear x) (L.b.linear x)
      (block (D x) diskSet) (block (D x) diskSetᶜ) (d.linear x) (g.linear x)
      t r ht.1 ht.2.1 hr.1 hr.2.1 hrx (he x) (hf x) (normalBounds H r hr (x,s)).1 (hg x) u
    have hu : k x (u,0) = K.r x v := by
      change B x (K.r x v) + (0 : (cyl E).Fiber (x,s)) = _
      erw [add_zero,← K.left x (B x (K.r x v)),hv]
    erw [hu] at h
    erw [(hp x).2,(hp x).1,h]
    erw [← hv,K.left]
end

theorem invariant : invariantType.{u} := by
  intro X _ _ _ E P R L M H h0 h1 hL hM
  obtain ⟨r,hr⟩ := existence H
  obtain ⟨N,i,p,h,ci,cp⟩ := ambient (cyl E)
  let J : Embedding (cyl E) N := ⟨i,p,h,ci,cp⟩
  exact isoFromRealization (endpointRealization J L H 0 h0 r hr hL)
    (endpointRealization J M H 1 h1 r hr hM)
    (cylinderConjugate _ (embeddedProjection_cont J H r hr) (embeddedProjection_idem J H r hr))


open PlaneBundle.Assembly Bundle
open scoped Topology
section
variable {Z : Type*} [TopologicalSpace Z] {ι : Type} [TopologicalSpace ι] [DiscreteTopology ι]
  (f : C(X,ι)) (D : ∀ i, VBundle ℂ (Level f i)) (i : ι)

/-! ### Continuity of the assembled direct-sum coordinates -/

def packedBase (x : Level f i) : Base f D (D i).rank :=
  ⟨x.val,show (D (f x.val)).rank = (D i).rank by rw [x.property]⟩

def packed (x : Level f i) (v : (D i).E x) : (assemble f D).Total :=
  ⟨(D i).rank,⟨packedBase f D i x,(coordinates (D i) _ rfl)
    (VectorBundle.continuousLinearEquivAt ℂ (D i).F (D i).E x v)⟩⟩

lemma packedChart (x a : Level f i) (v : (D i).E x)
    (hx : x ∈ (chart (D i) a).baseSet) :
    ((core f D (D i).rank).localTriv ⟨i,⟨a,rfl⟩⟩
      ⟨packedBase f D i x,(coordinates (D i) _ rfl)
        (VectorBundle.continuousLinearEquivAt ℂ (D i).F (D i).E x v)⟩).2 =
    (coordinates (D i) _ rfl) ((chart (D i) a) ⟨x,v⟩).2 := by
  obtain ⟨x,h⟩ := x
  subst i
  let b : Level f (f x) := ⟨x,rfl⟩
  let V := D (f x)
  let e := coordinates V _ rfl
  change transition f D V.rank ⟨f x,⟨b,rfl⟩⟩ ⟨f x,⟨a,rfl⟩⟩ (packedBase f D _ b)
    (e (VectorBundle.continuousLinearEquivAt ℂ V.F V.E b v)) = _
  rw [same f D V.rank (i := f x) ⟨b,rfl⟩ ⟨a,rfl⟩ (packedBase f D _ b) rfl]
  have hb := FiberBundle.mem_baseSet_trivializationAt V.F V.E b
  change e (((chart V b).coordChangeL ℂ (chart V a) b)
    (e.symm (e ((chart V b).continuousLinearEquivAt ℂ b hb v)))) = _
  rw [ContinuousLinearEquiv.symm_apply_apply,
    ← Trivialization.comp_continuousLinearEquivAt_eq_coord_change _ _ ⟨hb,hx⟩,
    ContinuousLinearEquiv.trans_apply,ContinuousLinearEquiv.symm_apply_apply]
  rfl

lemma packedCont (x : Z → Level f i) (hx : Continuous x) (v : ∀ z, (D i).E (x z)) :
    Continuous (fun z => packed f D i (x z) (v z)) ↔
      Continuous (fun z => (⟨x z,v z⟩ : (D i).Total)) := by
  let V := D i
  let e := coordinates V _ rfl
  let C := core f D V.rank
  let y := fun z => packedBase f D i (x z)
  have cy : Continuous y := (continuous_subtype_val.comp hx).subtype_mk _
  let w : Z → C.TotalSpace := fun z => ⟨y z,e (VectorBundle.continuousLinearEquivAt ℂ V.F V.E (x z) (v z))⟩
  have hp : Continuous (fun z => packed f D i (x z) (v z)) ↔ Continuous w :=
    (Topology.IsEmbedding.sigmaMk («σ» := fun n => ((assemble f D).part n).Total)
      (i := V.rank)).isInducing.continuous_iff.symm
  rw [hp,continuous_iff_continuousAt,continuous_iff_continuousAt]
  apply forall_congr'
  intro z
  let a : Index f D V.rank := ⟨i,⟨x z,rfl⟩⟩
  have hz : w z ∈ (C.localTriv a).source :=
    ⟨(x z).property,FiberBundle.mem_baseSet_trivializationAt V.F V.E (x z)⟩
  conv_rhs => rw [FiberBundle.continuousAt_totalSpace]
  rw [ContinuousAt,(C.localTriv a).tendsto_nhds_iff hz]
  refine and_congr (iff_of_true cy.continuousAt hx.continuousAt) ?_
  let q := fun u => ((chart V (x z)) ⟨x u,v u⟩).2
  have he : (fun u => (C.localTriv a (w u)).2) =ᶠ[𝓝 z] (fun u => e (q u)) := by
    filter_upwards [hx.continuousAt (x := z) ((chart V (x z)).open_baseSet.mem_nhds
      (FiberBundle.mem_baseSet_trivializationAt V.F V.E (x z)))] with u hu
    exact packedChart f D i _ _ _ hu
  change ContinuousAt (fun u => (C.localTriv a (w u)).2) z ↔ ContinuousAt q z
  rw [continuousAt_congr he]
  exact e.toHomeomorph.isInducing.continuousAt_iff.symm
end

section
variable {Z : Type*} [TopologicalSpace Z] (A B : PlaneBundle ℂ X)

lemma jointCont {Y : Type*} [TopologicalSpace Y] (n : ℕ) (g : C(Y,Level A.rank n))
    (x : Z → Y) (hx : Continuous x) (v : ∀ z, A.Fiber (g (x z)).val) :
    Continuous (fun z => (⟨x z,atLevel A n (g (x z)) (v z)⟩ :
      ((A.part n).pullback g).Total)) ↔
    Continuous (fun z => A.point (g (x z)).val (v z)) := by
  rw [level_cont A n (fun z => g (x z)) v]
  constructor
  · exact fun h => (Pullback.continuous_lift (A.part n).F (A.part n).E (⇑g)).comp h
  · intro h
    apply (inducing_pullbackTotalSpaceEmbedding (A.part n).F (A.part n).E (⇑g)).continuous_iff.mpr
    exact hx.prodMk h

lemma pairLevel (i : ℕ × ℕ) (x : Z → Level (A.rank.prodMk B.rank) i) (hx : Continuous x)
    (v : ∀ z, A.Fiber (x z).val) (w : ∀ z, B.Fiber (x z).val) :
    Continuous (fun z => (A.sum B).point (x z).val (coords A B (x z).val (v z,w z))) ↔
    Continuous (fun z => A.point (x z).val (v z)) ∧ Continuous (fun z => B.point (x z).val (w z)) := by
  let f := A.rank.prodMk B.rank
  let g : C(Level f i,Level A.rank i.1) :=
    ⟨fun x => ⟨x.val,congrArg Prod.fst x.property⟩,continuous_subtype_val.subtype_mk _⟩
  let h : C(Level f i,Level B.rank i.2) :=
    ⟨fun x => ⟨x.val,congrArg Prod.snd x.property⟩,continuous_subtype_val.subtype_mk _⟩
  let D := fun j => (jointLeft A B j).sum (jointRight A B j)
  have eq (a : Level f i) (u : A.Fiber a.val) (y : B.Fiber a.val) :
      (A.sum B).point a.val (coords A B a.val (u,y)) = packed f D i a
        (atLevel A i.1 (g a) u,atLevel B i.2 (h a) y) := by
    obtain ⟨b,hb⟩ := a
    subst i
    rfl
  have ee := fun z => eq (x z) (v z) (w z)
  rw [funext ee]
  refine (packedCont f D i x hx (fun z => (atLevel A i.1 (g (x z)) (v z),atLevel B i.2 (h (x z)) (w z)))).trans ?_
  refine Iff.trans ?_ (and_congr (jointCont A i.1 g x hx v) (jointCont B i.2 h x hx w))
  let U := jointLeft A B i
  let V := jointRight A B i
  refine (FiberBundle.Prod.isInducing_diag U.F U.E V.F V.E).continuous_iff.trans ?_
  exact ⟨fun h => ⟨h.fst,h.snd⟩,fun h => h.1.prodMk h.2⟩

end

section
variable {Z : Type*} [TopologicalSpace Z]
lemma viaLevels {ι : Type} [TopologicalSpace ι] [DiscreteTopology ι]
    (r : C(Z,ι)) {Y : Type*} [TopologicalSpace Y] (a : Z → Y) :
    Continuous a ↔ ∀ i, Continuous (fun z : Level r i => a z.val) := by
  refine ⟨fun h _ => h.comp continuous_subtype_val,fun h => continuous_iff_continuousAt.mpr ?_⟩
  intro z
  have ho : IsOpen {y | r y = r z} := (isOpen_discrete ({r z} : Set ι)).preimage r.continuous
  exact (continuousOn_iff_continuous_domRestrict.mpr (h (r z))).continuousAt
    (ho.mem_nhds (show r z = r z from rfl))

lemma pairCont (A B : PlaneBundle ℂ X) (x : Z → X) (hx : Continuous x)
    (v : ∀ z, A.Fiber (x z)) (w : ∀ z, B.Fiber (x z)) :
    Continuous (fun z => (A.sum B).point (x z) (coords A B (x z) (v z,w z))) ↔
    Continuous (fun z => A.point (x z) (v z)) ∧ Continuous (fun z => B.point (x z) (w z)) := by
  let r := (A.rank.prodMk B.rank).comp ⟨x,hx⟩
  rw [viaLevels r,viaLevels r (fun z => A.point (x z) (v z)),
    viaLevels r (fun z => B.point (x z) (w z)),← forall_and]
  exact forall_congr' fun i => pairLevel A B i (fun z : Level r i => ⟨x z.val,z.property⟩)
    ((hx.comp continuous_subtype_val).subtype_mk _) (fun z => v z.val) (fun z => w z.val)
end

lemma unpairCont {Z : Type*} [TopologicalSpace Z] (A B : PlaneBundle ℂ X)
    (x : Z → X) (hx : Continuous x) (v : ∀ z, (A.sum B).Fiber (x z))
    (h : Continuous (fun z => (A.sum B).point (x z) (v z))) :
    Continuous (fun z => A.point (x z) (((coords A B (x z)).symm (v z)).1)) ∧
    Continuous (fun z => B.point (x z) (((coords A B (x z)).symm (v z)).2)) := by
  apply (pairCont A B x hx _ _).mp
  simpa only [Prod.mk.eta,LinearEquiv.apply_symm_apply]

def sumHom {A B C D : PlaneBundle ℂ X} (i : A.Hom C) (j : B.Hom D) : (A.sum B).Hom (C.sum D) where
  linear x := (coords C D x).toLinearMap.comp
    (((i.linear x).prodMap (j.linear x)).comp (coords A B x).symm.toLinearMap)
  continuous := by
    let V := A.sum B
    have h := unpairCont A B V.proj (proj_cont V) V.vector (taut V)
    exact (pairCont C D V.proj (proj_cont V) _ _).mpr
      ⟨hom_cont i _ _ h.1,hom_cont j _ _ h.2⟩

/-! ### Naturality and direct sums -/

lemma relateMap {W Y : Type} [AddCommGroup W] [Module ℂ W] [AddCommGroup Y] [Module ℂ Y]
    (A B D : Module.End ℂ W) (A' B' G : Module.End ℂ Y)
    (l : W →ₗ[ℂ] Y) (ha : ∀ v, l (A v) = A' (l v)) (hb : ∀ v, l (B v) = B' (l v))
    (s t : ℂ) (ht : Function.Surjective (A + t • B))
    (hd : D.comp (A + t • B) = t • A + B)
    (hg : G.comp (A' + s • B') = s • A' + B') (w : W) :
    G ((1-s*t) • l w + (s-t) • l (D w)) = (s-t) • l w + (1-s*t) • l (D w) := by
  obtain ⟨u,rfl⟩ := ht w
  have he := LinearMap.congr_fun hd u
  rw [LinearMap.comp_apply] at he
  have h' := LinearMap.congr_fun hg (l u)
  simp only [LinearMap.comp_apply,LinearMap.add_apply,LinearMap.smul_apply] at h'
  rw [he]
  simp only [LinearMap.add_apply,LinearMap.smul_apply,map_add,map_smul,ha,hb]
  rw [map_add,map_smul] at h'
  calc
    _ = (1-t^2) • (G (A' (l u)) + s • G (B' (l u))) := by module
    _ = _ := by rw [h']; module

def Presents (L : Data E) (P : PlaneBundle ℂ X) (i : P.Hom E) (p : E.Hom P) : Prop :=
  ∃ t Q e d g, Split L t P Q e d g ∧ ∀ x,
    let f := (coords P Q x).trans (fiberIso e x)
    (∀ v, i.linear x v = f (v,0)) ∧ (∀ w, p.linear x w = (f.symm w).1)

lemma presents (L : Data E) (h : Inner L P) : ∃ i p, Presents L P i p := by
  obtain ⟨t,Q,e,d,g,h⟩ := h
  obtain ⟨i,p,hp⟩ := h.2.1
  exact ⟨i,p,t,Q,e,d,g,h,hp⟩

lemma Presents.left {L : Data E} {i : P.Hom E} {p : E.Hom P} (h : Presents L P i p)
    (x : X) (v : P.Fiber x) : p.linear x (i.linear x v) = v := by
  obtain ⟨_,_,_,_,_,_,he⟩ := h
  rw [(he x).1,(he x).2,LinearEquiv.symm_apply_apply]

lemma innerMapped {U V R S W Y : Type}
    [AddCommGroup U] [Module ℂ U] [FiniteDimensional ℂ U]
    [AddCommGroup V] [Module ℂ V] [AddCommGroup R] [Module ℂ R]
    [AddCommGroup S] [Module ℂ S] [AddCommGroup W] [Module ℂ W] [AddCommGroup Y] [Module ℂ Y]
    (f : (U × V) ≃ₗ[ℂ] W) (k : (R × S) ≃ₗ[ℂ] Y)
    (A B : Module.End ℂ W) (A' B' : Module.End ℂ Y)
    (l : W →ₗ[ℂ] Y) (ha : ∀ v, l (A v) = A' (l v)) (hb : ∀ v, l (B v) = B' (l v))
    (d : Module.End ℂ U) (g : Module.End ℂ V)
    (p : Module.End ℂ R) (q : Module.End ℂ S)
    (s t : ℝ) (hs : 0 ≤ s) (hs' : s < 1) (ht : 0 ≤ t) (ht' : t < 1)
    (h : Function.Surjective (A + (t : ℂ) • B))
    (hf : (f.conj (d.prodMap g)).comp (A + (t : ℂ) • B) = (t : ℂ) • A + B)
    (hk : (k.conj (p.prodMap q)).comp (A' + (s : ℂ) • B') = (s : ℂ) • A' + B')
    (hd : ∀ r : ℂ, 1 ≤ ‖r‖ → Function.Bijective (r • (1 : Module.End ℂ U) - d))
    (hq : ∀ r : ℂ, ‖r‖ ≤ 1 → Function.Bijective (r • (1 : Module.End ℂ S) - q))
    (v : U) : k ((k.symm (l (f (v,0)))).1,0) = l (f (v,0)) := by
  let T := (LinearMap.snd ℂ R S).comp (k.symm.toLinearMap.comp
    (l.comp (f.toLinearMap.comp (LinearMap.inl ℂ U V))))
  have he : T = 0 := by
    refine noCross d q T hd hq _ _ (diskRatio s t hs hs' ht ht') ?_
    intro u
    have hh := relateMap A B _ A' B' _ l ha hb s t h hf hk (f (u,0))
    simp only [LinearEquiv.conj_apply_apply, LinearEquiv.symm_apply_apply,
      LinearMap.prodMap_apply,map_zero] at hh
    have hr := congrArg k.symm hh
    rw [LinearEquiv.symm_apply_apply,map_add,map_smul,map_smul,map_add,map_smul,map_smul] at hr
    exact congrArg Prod.snd hr
  have hv : (k.symm (l (f (v,0)))).2 = 0 := LinearMap.congr_fun he v
  rw [← hv,Prod.mk.eta,LinearEquiv.apply_symm_apply]


lemma natural {F : PlaneBundle ℂ X} {L : Data E} {M : Data F}
    {i : P.Hom E} {p : E.Hom P} {j : R.Hom F} {q : F.Hom R}
    (hL : Presents L P i p) (hM : Presents M R j q) (x : X)
    (l : E.Fiber x →ₗ[ℂ] F.Fiber x)
    (ha : ∀ v, l (L.a.linear x v) = M.a.linear x (l v))
    (hb : ∀ v, l (L.b.linear x v) = M.b.linear x (l v))
    (v : P.Fiber x) : j.linear x (q.linear x (l (i.linear x v))) = l (i.linear x v) := by
  obtain ⟨t,Q,e,d,g,⟨ht,_,hf,hd,_⟩,hi⟩ := hL
  obtain ⟨s,S,b,m,n,⟨hs,_,hk,_,hn⟩,hj⟩ := hM
  let f := (coords P Q x).trans (fiberIso e x)
  let k := (coords R S x).trans (fiberIso b x)
  erw [(hi x).1,(hj x).2,(hj x).1]
  exact innerMapped f k (L.a.linear x) (L.b.linear x) (M.a.linear x) (M.b.linear x)
    l ha hb (d.linear x) (g.linear x) (m.linear x) (n.linear x) s t hs.1 hs.2.1 ht.1 ht.2.1
    (ht.2.2 t ⟨le_rfl,ht.2.1.le⟩ x).2 (hf x) (hk x) (hd x) (hn x) v

section
variable {U V W : Type} [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W]
def leftIn (f : (U × V) ≃ₗ[ℂ] W) := f.toLinearMap.comp (LinearMap.inl ℂ U V)
def rightIn (f : (U × V) ≃ₗ[ℂ] W) := f.toLinearMap.comp (LinearMap.inr ℂ U V)
def leftOut (f : (U × V) ≃ₗ[ℂ] W) := (LinearMap.fst ℂ U V).comp f.symm.toLinearMap
def rightOut (f : (U × V) ≃ₗ[ℂ] W) := (LinearMap.snd ℂ U V).comp f.symm.toLinearMap

lemma blockMaps (f : (U × V) ≃ₗ[ℂ] W) (a : Module.End ℂ U) (b : Module.End ℂ V)
    (c : Module.End ℂ W) (h : c = f.conj (a.prodMap b)) :
    (∀ v, leftIn f (a v) = c (leftIn f v)) ∧
    (∀ v, rightIn f (b v) = c (rightIn f v)) ∧
    (∀ v, leftOut f (c v) = a (leftOut f v)) ∧
    (∀ v, rightOut f (c v) = b (rightOut f v)) := by
  subst c
  simp [leftIn,rightIn,leftOut,rightOut,LinearEquiv.conj_apply_apply]
end

theorem additive : additiveType.{u} := by
  intro X _ _ _ E F P R S L M N h hL hM hN
  obtain ⟨i,p,hp⟩ := presents L hL
  obtain ⟨j,q,hq⟩ := presents M hM
  obtain ⟨k,r,hr⟩ := presents N hN
  have ha (x : X) := blockMaps (coords E F x) (L.a.linear x) (M.a.linear x) (N.a.linear x) (h x).1
  have hb (x : X) := blockMaps (coords E F x) (L.b.linear x) (M.b.linear x) (N.b.linear x) (h x).2
  refine ⟨⟨compose (sumHom p q) k,compose r (sumHom i j),?_,?_⟩⟩
  · intro x v
    let f := coords E F x
    let g := coords P R x
    have e := natural hr hp x (leftOut f) (ha x).2.2.1 (hb x).2.2.1 v
    have d := natural hr hq x (rightOut f) (ha x).2.2.2 (hb x).2.2.2 v
    let w := k.linear x v
    let u := (p.linear x (leftOut f w),q.linear x (rightOut f w))
    change r.linear x (f (((i.linear x).prodMap (j.linear x)) (g.symm (g u)))) = v
    have he : ((i.linear x).prodMap (j.linear x)) u = f.symm w := Prod.ext e d
    erw [LinearEquiv.symm_apply_apply,he,LinearEquiv.apply_symm_apply]
    exact hr.left x v
  · intro x v
    let f := coords E F x
    let g := coords P R x
    obtain ⟨⟨a,b⟩,rfl⟩ := g.surjective v
    have e := natural hp hr x (leftIn f) (ha x).1 (hb x).1 a
    have d := natural hq hr x (rightIn f) (ha x).2.1 (hb x).2.1 b
    let w := f (i.linear x a,j.linear x b)
    have hw : w = leftIn f (i.linear x a) + rightIn f (j.linear x b) := by
      change f (_,_) = f (_,0) + f (0,_)
      erw [← map_add, Prod.mk_add_mk,add_zero,zero_add]
      rfl
    have he : k.linear x (r.linear x w) = w := by
      erw [hw,map_add (r.linear x),map_add (k.linear x),e,d]
      rfl
    change g (((p.linear x).prodMap (q.linear x)) (f.symm (k.linear x
      (r.linear x (f (((i.linear x).prodMap (j.linear x)) (g.symm (g (a,b))))))))) = g (a,b)
    erw [LinearEquiv.symm_apply_apply]
    change g (((p.linear x).prodMap (q.linear x)) (f.symm (k.linear x (r.linear x w)))) = _
    erw [he]
    unfold w
    erw [LinearEquiv.symm_apply_apply]
    exact congrArg g (Prod.ext (hp.left x a) (hq.left x b))

end IndexGeometry.TOP05.Pencil
end

noncomputable section
namespace IndexGeometry.TOP05.Pencil
open PencilSpec PlaneBundle Transport JointTopology JointTopology.Bundles Bundle Set unitInterval
open scoped Topology
universe u
variable {X : Type u} [TopologicalSpace X] {N n : ℕ}

/-! ### Bundle charts for a continuous idempotent of varying rank -/

structure ProjectionData (X : Type u) [TopologicalSpace X] (N : ℕ) where
  A : X → Op N
  cont : Continuous A
  idem : ∀ x, A x * A x = A x

namespace ProjectionData
variable (D : ProjectionData X N)
def space (x : X) := LinearMap.range (D.A x).toLinearMap
lemma fixed (x) (v : Std N) : D.A x v ∈ D.space x := ⟨v,rfl⟩
lemma fix (x) (v : D.space x) : D.A x v = (v : Std N) := by
  obtain ⟨_,w,rfl⟩ := v
  exact DFunLike.congr_fun (D.idem x) w

def rank : C(X,ℕ) where
  toFun x := Module.finrank ℂ (D.space x)
  continuous_toFun := by
    apply continuous_iff_continuousAt.mpr
    intro x
    have h := localFrames (fun y => (D.A y).toLinearMap)
      (continuous_clm_apply.mp D.cont) (fun y v => DFunLike.congr_fun (D.idem y) v)
    obtain ⟨U,n,s,ho,hx,_,he⟩ := h x
    have hr (y) (hy : y ∈ U) : Module.finrank ℂ (D.space y) = n := by
      let b : Fin n → Std N := fun j => s j y
      have h1 : LinearIndependent ℂ b := (he y hy).1
      have h2 : Submodule.span ℂ (Set.range b) = D.space y := (he y hy).2
      rw [← h2, finrank_span_eq_card h1,Fintype.card_fin]
    apply (continuousAt_const (y := n)).congr_of_eventuallyEq
    filter_upwards [ho.mem_nhds hx] with y hy
    exact hr y hy

abbrev Base (n : ℕ) := Level D.rank n
def basis (x : D.Base n) : Std n ≃ₗ[ℂ] D.space x.val :=
  LinearEquiv.ofFinrankEq _ _ (by
    change Module.finrank ℂ (Fin n → ℂ) = D.rank x.val
    rw [x.property]; simp)
def ins (x : D.Base n) : Std n →L[ℂ] Std N :=
  ((D.space x.val).subtype.comp (D.basis x).toLinearMap).toContinuousLinearMap
def out (x : D.Base n) : Std N →L[ℂ] Std n :=
  ((D.basis x).symm.toLinearMap.comp (D.A x.val).toLinearMap.rangeRestrict).toContinuousLinearMap

lemma insOut (x : D.Base n) (v : Std N) : D.ins x (D.out x v) = D.A x.val v :=
  congrArg Subtype.val ((D.basis x).apply_symm_apply ⟨D.A x.val v,D.fixed _ _⟩)
lemma outIns (x : D.Base n) (v : Std n) : D.out x (D.ins x v) = v := by
  apply (D.basis x).injective
  apply Subtype.ext
  exact (D.insOut x (D.ins x v)).trans (D.fix _ (D.basis x v))

def move (a x : D.Base n) := link (D.A a.val) (D.A x.val)
def dom (a : D.Base n) := {x | IsUnit (D.move a x)}
lemma cmove (a : D.Base n) : Continuous (D.move a) := by
  have c := D.cont
  unfold move link
  fun_prop
lemma op (a : D.Base n) : IsOpen (D.dom a) := Units.isOpen.preimage (D.cmove a)
lemma mem (a : D.Base n) : a ∈ D.dom a := by
  change IsUnit (link _ _)
  rw [linkSelf _ (D.idem _)]
  exact isUnit_one

def inc (a x : D.Base n) := (D.move a x).comp (D.ins a)
def ret (a x : D.Base n) := (D.out a).comp (Ring.inverse (D.move a x))

lemma retInc (a x : D.Base n) (hx : x ∈ D.dom a) (v : Std n) : D.ret a x (D.inc a x v) = v := by
  change D.out a (Ring.inverse (D.move a x) (D.move a x (D.ins a v))) = _
  rw [← mul_apply_eq_comp,Ring.inverse_mul_cancel _ hx]
  exact D.outIns a v

lemma incRet (a x : D.Base n) (hx : x ∈ D.dom a) (v : Std N) : D.inc a x (D.ret a x v) = D.A x.val v := by
  have he : D.A x.val * D.move a x = D.move a x * D.A a.val := linkEq _ _ (D.idem _) (D.idem _)
  change D.move a x (D.ins a (D.out a (Ring.inverse (D.move a x) v))) = _
  rw [D.insOut,← mul_apply_eq_comp,← he,← mul_apply_eq_comp,mul_assoc,Ring.mul_inverse_cancel _ hx,mul_one]

lemma fixInc (a x : D.Base n) (v : Std n) : D.A x.val (D.inc a x v) = D.inc a x v := by
  have he : D.A x.val * D.move a x = D.move a x * D.A a.val := linkEq _ _ (D.idem _) (D.idem _)
  exact (DFunLike.congr_fun he (D.ins a v)).trans (congrArg (D.move a x) (D.fix _ (D.basis a v)))

lemma cinc (a : D.Base n) : Continuous (D.inc a) :=
  continuous_clm_apply.mpr fun _ => (D.cmove a).clm_apply continuous_const
lemma cret (a : D.Base n) {x} (hx : x ∈ D.dom a) : ContinuousAt (D.ret a) x := by
  have h : ContinuousAt Ring.inverse (D.move a x) := by
    obtain ⟨u,hu⟩ := (show IsUnit (D.move a x) from hx)
    rw [← hu]
    exact NormedRing.inverse_continuousAt u
  have hc : ContinuousAt (fun y => Ring.inverse (D.move a y)) x := h.comp (D.cmove a).continuousAt
  exact continuousAt_clm_apply.mpr fun v => (D.out a).continuous.continuousAt.comp
    (hc.clm_apply (continuousAt_const (y := v)))

def atlas (n : ℕ) : VectorBundleCore ℂ (D.Base n) (Std n) (D.Base n) where
  baseSet := D.dom
  isOpen_baseSet := D.op
  indexAt := id
  mem_baseSet_at := D.mem
  coordChange a b x := (D.ret b x).comp (D.inc a x)
  coordChange_self a x h v := D.retInc a x h v
  coordChange_comp a b c x h v := by
    change D.ret c x (D.inc b x (D.ret b x (D.inc a x v))) = _
    rw [D.incRet b x h.1.2,D.fixInc]
    rfl
  continuousOn_coordChange a b := by
    apply continuousOn_clm_apply.mpr
    intro v x hx
    exact ((D.cret b hx.2).clm_apply ((D.cinc a).continuousAt.clm_apply
      (continuousAt_const (y := v)))).continuousWithinAt

def bundle : PlaneBundle ℂ X where
  rank := D.rank
  part n := {
    F := Std n
    E := (D.atlas n).Fiber
    addE := fun _ => inferInstanceAs (IsTopologicalAddGroup (Std n))
    smulE := fun _ => inferInstanceAs (ContinuousSMul ℂ (Std n)) }
  dimension n := by change Module.finrank ℂ (Fin n → ℂ) = n; simp

lemma incCont (n : ℕ) : Continuous (fun p : (D.atlas n).TotalSpace => D.inc p.1 p.1 p.2) := by
  apply continuous_iff_continuousAt.mpr
  intro p
  let a := p.1
  have cp : Continuous (fun q : (D.atlas n).TotalSpace => q.1) :=
    FiberBundle.continuous_proj _ _
  have ht := ((D.atlas n).localTriv a).continuousAt
    (show p ∈ ((D.atlas n).localTriv a).source from D.mem a)
  apply (((D.cinc a).comp cp).continuousAt.clm_apply ht.snd).congr_of_eventuallyEq
  filter_upwards [cp.continuousAt ((D.op a).mem_nhds (D.mem a))] with q hq
  change D.inc q.1 q.1 q.2 = D.inc a q.1 (D.ret a q.1 (D.inc q.1 q.1 q.2))
  erw [D.incRet a _ hq,D.fixInc]

lemma retCont {Z : Type*} [TopologicalSpace Z] (x : Z → D.Base n) (v : Z → Std N)
    (hx : Continuous x) (hv : Continuous v) :
    Continuous (fun z => (⟨x z,D.ret (x z) (x z) (v z)⟩ : (D.atlas n).TotalSpace)) := by
  apply continuous_iff_continuousAt.mpr
  intro z
  let a := x z
  rw [FiberBundle.continuousAt_totalSpace]
  refine ⟨hx.continuousAt,?_⟩
  have hc : ContinuousAt (fun y => D.ret a (x y)) z := (D.cret a (D.mem a)).comp hx.continuousAt
  apply (hc.clm_apply hv.continuousAt).congr_of_eventuallyEq
  filter_upwards [hx.continuousAt ((D.op a).mem_nhds (D.mem a))] with y hy
  change D.ret a (x y) (D.inc (x y) (x y) (D.ret (x y) (x y) (v y))) = D.ret a (x y) (v y)
  rw [D.incRet _ _ (D.mem _),← D.incRet a _ hy (v y),D.retInc a _ hy]

def embedding : Embedding D.bundle N where
  i x := (D.inc (n := D.rank x) ⟨x,rfl⟩ ⟨x,rfl⟩).toLinearMap
  r x := (D.ret (n := D.rank x) ⟨x,rfl⟩ ⟨x,rfl⟩).toLinearMap
  left x := D.retInc _ _ (D.mem _)
  ci := by
    apply continuous_sigma_iff.mpr
    intro m
    apply (D.incCont m).congr
    rintro ⟨⟨x,h⟩,v⟩
    subst m
    rfl
  cr := by
    let r := D.rank.comp (ContinuousMap.fst : C(X × Std N,X))
    apply local_rank r
    intro m
    let x := fun z : Level r m => (⟨z.val.1,z.property⟩ : D.Base m)
    have hx : Continuous x := continuous_subtype_val.fst.subtype_mk _
    apply (continuous_sigmaMk.comp (D.retCont x (fun z => z.val.2) hx continuous_subtype_val.snd)).congr
    rintro ⟨⟨y,v⟩,h⟩
    change D.rank y = m at h
    subst m
    rfl

lemma realizes (x : X) (v : Std N) : D.embedding.i x (D.embedding.r x v) = D.A x v :=
  D.incRet (n := D.rank x) ⟨x,rfl⟩ _ (D.mem _) v
end ProjectionData

variable {E P Q : PlaneBundle ℂ X}
lemma pointAdd (J : Embedding E N) {Z : Type*} [TopologicalSpace Z]
    (x : Z → X) (hx : Continuous x) (v w : ∀ z, E.Fiber (x z))
    (hv : Continuous (fun z => E.point (x z) (v z)))
    (hw : Continuous (fun z => E.point (x z) (w z))) :
    Continuous (fun z => E.point (x z) (v z + w z)) := by
  have h : Continuous (fun z => J.i (x z) (v z + w z)) := by
    simp_rw [map_add]
    exact (J.ci.comp hv).add (J.ci.comp hw)
  have c := J.cr.comp (hx.prodMk h)
  simp only [Function.comp_def,J.left] at c
  exact c

def addMap (J : Embedding E N) (i : P.Hom E) (j : Q.Hom E) : (P.sum Q).Hom E where
  linear x := ((i.linear x).coprod (j.linear x)).comp (coords P Q x).symm.toLinearMap
  continuous := by
    let V := P.sum Q
    have h := unpairCont P Q V.proj (proj_cont V) V.vector (taut V)
    exact pointAdd J V.proj (proj_cont V) _ _ (hom_cont i _ _ h.1) (hom_cont j _ _ h.2)

def pairMap (i : E.Hom P) (j : E.Hom Q) : E.Hom (P.sum Q) where
  linear x := (coords P Q x).toLinearMap.comp ((i.linear x).prod (j.linear x))
  continuous := (pairCont P Q E.proj (proj_cont E) _ _).mpr ⟨i.continuous,j.continuous⟩

def projectTo (J : Embedding E N) (D : ProjectionData X N) : E.Hom D.bundle :=
  via J D.embedding (fun _ => 1) continuous_const
def includeFrom (J : Embedding E N) (D : ProjectionData X N) : D.bundle.Hom E :=
  via D.embedding J (fun _ => 1) continuous_const

structure Image (E : PlaneBundle ℂ X) (p : ∀ x, Module.End ℂ (E.Fiber x)) where
  V : PlaneBundle ℂ X
  i : V.Hom E
  r : E.Hom V
  left : ∀ x v, r.linear x (i.linear x v) = v
  right : ∀ x v, i.linear x (r.linear x v) = p x v

/-! ### Realization of an idempotent on a plane bundle -/

def imageOf (J : Embedding E N) (p : ∀ x, Module.End ℂ (E.Fiber x))
    (c : ∀ v, Continuous (fun x => J.i x (p x (J.r x v))))
    (h : ∀ x v, p x (p x v) = p x v) : Image E p := by
  let A := fun x => ((J.i x).comp ((p x).comp (J.r x))).toContinuousLinearMap
  have hi (x) : A x * A x = A x := by
    apply ContinuousLinearMap.ext
    intro v
    change J.i x (p x (J.r x (J.i x (p x (J.r x v))))) = J.i x (p x (J.r x v))
    rw [J.left,h]
  let D : ProjectionData X N := ⟨A,continuous_clm_apply.mpr c,hi⟩
  refine ⟨D.bundle,includeFrom J D,projectTo J D,?_,?_⟩
  · intro x v
    let y := D.embedding.i x v
    have hy : y = J.i x (p x (J.r x y)) := by
      exact (congrArg (D.embedding.i x) (D.embedding.left x v)).symm.trans (D.realizes x y)
    have he : J.i x (J.r x y) = y := by
      conv_lhs => rw [hy,J.left]
      exact hy.symm
    change D.embedding.r x (J.i x (J.r x y)) = v
    rw [he]
    exact D.embedding.left x v
  · intro x v
    change J.r x (D.embedding.i x (D.embedding.r x (J.i x v))) = _
    rw [D.realizes]
    change J.r x (J.i x (p x (J.r x (J.i x v)))) = _
    rw [J.left,J.left]

section
variable {p q : ∀ x, Module.End ℂ (E.Fiber x)} (U : Image E p) (V : Image E q)
lemma Image.inj (x : X) : Function.Injective (U.i.linear x) :=
  Function.LeftInverse.injective (g := U.r.linear x) (U.left x)

lemma Image.fix (x : X) (u : U.V.Fiber x) : p x (U.i.linear x u) = U.i.linear x u := by
  erw [← U.right,U.left]

lemma crossZero (h : ∀ x v, p x v + q x v = v) (x : X) (v : V.V.Fiber x) :
    U.r.linear x (V.i.linear x v) = 0 := by
  have he := h x (V.i.linear x v)
  erw [V.fix] at he
  apply U.inj x
  erw [U.right,map_zero]
  let y : E.Fiber x := V.i.linear x v
  change p x y + y = y at he
  change p x y = (0 : E.Fiber x)
  exact add_right_cancel (he.trans (zero_add y).symm)

def splitIso (J : Embedding E N) (h : ∀ x v, p x v + q x v = v) : (U.V.sum V.V).Iso E where
  hom := addMap J U.i V.i
  inv := pairMap U.r V.r
  left x v := by
    let f := coords U.V V.V x
    obtain ⟨⟨u,w⟩,rfl⟩ := f.surjective v
    let i : U.V.Fiber x →ₗ[ℂ] E.Fiber x := U.i.linear x
    let j : V.V.Fiber x →ₗ[ℂ] E.Fiber x := V.i.linear x
    let a : E.Fiber x →ₗ[ℂ] U.V.Fiber x := U.r.linear x
    let b : E.Fiber x →ₗ[ℂ] V.V.Fiber x := V.r.linear x
    change f ((a.prod b) ((i.coprod j) (f.symm (f (u,w))))) = f (u,w)
    rw [LinearEquiv.symm_apply_apply]
    apply congrArg f
    apply Prod.ext
    · change a (i u + j w) = u
      rw [map_add]
      erw [U.left,crossZero U V h,add_zero]
    · change b (i u + j w) = w
      rw [map_add]
      erw [V.left,crossZero V U (fun y z => (add_comm _ _).trans (h y z)),zero_add]
  right x v := by
    let f := coords U.V V.V x
    change ((U.i.linear x).coprod (V.i.linear x)) (f.symm (f (U.r.linear x v,V.r.linear x v))) = v
    rw [LinearEquiv.symm_apply_apply]
    exact (congrArg₂ (· + ·) (U.right x v) (V.right x v)).trans (h x v)

lemma splitIso_apply (J : Embedding E N) (h : ∀ x v, p x v + q x v = v) (x : X)
    (u : U.V.Fiber x) (v : V.V.Fiber x) :
    ((coords U.V V.V x).trans (fiberIso (splitIso U V J h) x)) (u,v) =
      U.i.linear x u + V.i.linear x v := by
  let f := coords U.V V.V x
  change ((U.i.linear x).coprod (V.i.linear x)) (f.symm (f (u,v))) = _
  rw [LinearEquiv.symm_apply_apply]
  rfl
end

def normalHom (J : Embedding E N) (L : Data E) (t : ℝ) (ht : Good L t) : E.Hom E where
  linear := normal L t ht
  continuous := by
    have h := (via J J (ambientNormal J L t) (ambientNormal_cont J L t ht)).continuous
    apply h.congr
    intro p
    let x := E.proj p
    change E.point x (J.r x (ambientNormal J L t x (J.i x (E.vector p)))) = _
    rw [ambientNormal_eq J L t ht,J.left]
    rfl

section
variable (D : E.Hom E) (S : Set ℂ)
def partProj (x : X) : Module.End ℂ (E.Fiber x) :=
  Submodule.projection _ _ (spectralCompl (show Module.End ℂ (E.Fiber x) from D.linear x) S)

variable (U : Image E (partProj D S))
def partMap : U.V.Hom U.V := compose U.r (compose D U.i)

lemma partMember (x : X) (u : U.V.Fiber x) : U.i.linear x u ∈
    spectral (show Module.End ℂ (E.Fiber x) from D.linear x) S := by
  let a : Module.End ℂ (E.Fiber x) := D.linear x
  let y : E.Fiber x := U.i.linear x u
  exact (Submodule.projection_eq_self_iff (spectralCompl a S) y).mp (U.fix x u)

lemma partEq (x : X) (u : U.V.Fiber x) :
    U.i.linear x ((partMap D S U).linear x u) = D.linear x (U.i.linear x u) := by
  change U.i.linear x (U.r.linear x (D.linear x (U.i.linear x u))) = _
  erw [U.right]
  let a : Module.End ℂ (E.Fiber x) := D.linear x
  let y : E.Fiber x := U.i.linear x u
  exact Submodule.projection_apply_of_mem_left (spectralCompl a S)
    (spectralStable a S y (partMember D S U x u))

lemma partBij (x : X) (z : ℂ)
    (h : let a := (show Module.End ℂ (E.Fiber x) from D.linear x)
         Function.Bijective (z • (1 : Module.End ℂ (spectral a S)) - block a S)) :
    Function.Bijective (z • (1 : Module.End ℂ (U.V.Fiber x)) -
      (show Module.End ℂ (U.V.Fiber x) from (partMap D S U).linear x)) := by
  let d : Module.End ℂ (U.V.Fiber x) := (partMap D S U).linear x
  let a : Module.End ℂ (E.Fiber x) := D.linear x
  let i : U.V.Fiber x →ₗ[ℂ] E.Fiber x := U.i.linear x
  suffices hh : Function.Injective (z • (1 : Module.End ℂ (U.V.Fiber x)) - d) from
    ⟨hh,LinearMap.injective_iff_surjective.mp hh⟩
  apply LinearMap.ker_eq_bot.mp
  rw [LinearMap.ker_eq_bot']
  intro v hv
  let w : spectral a S := ⟨i v,partMember D S U x v⟩
  have hw : w = 0 := by
    apply h.1
    rw [map_zero]
    apply Subtype.ext
    change z • i v - a (i v) = 0
    have he : i (d v) = a (i v) := partEq D S U x v
    rw [← he,← map_smul,← map_sub]
    exact (congrArg i hv).trans (map_zero _)
  apply U.inj x
  erw [map_zero]
  exact congrArg Subtype.val hw
end

lemma complementProj (D : E.Hom E) (x) (v : E.Fiber x) :
    partProj D diskSet x v + partProj D diskSetᶜ x v = v := by
  let a : Module.End ℂ (E.Fiber x) := D.linear x
  unfold partProj
  simp only [compl_compl]
  exact Submodule.projection_add_projection_eq_self (spectralCompl a diskSet) v

lemma partIdem (D : E.Hom E) (S : Set ℂ) (x) (v : E.Fiber x) :
    partProj D S x (partProj D S x v) = partProj D S x v :=
  Submodule.projection_apply_of_mem_left _ (Submodule.projection_apply_mem _ _)

lemma conjugateSum {U V W : Type} [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W] (f : (U × V) ≃ₗ[ℂ] W)
    (a : Module.End ℂ U) (b : Module.End ℂ V) (m : Module.End ℂ W)
    (i : U →ₗ[ℂ] W) (j : V →ₗ[ℂ] W) (hf : ∀ u v, f (u,v) = i u + j v)
    (hi : ∀ u, i (a u) = m (i u)) (hj : ∀ v, j (b v) = m (j v)) :
    f.conj (a.prodMap b) = m := by
  ext y
  obtain ⟨⟨u,v⟩,rfl⟩ := f.surjective y
  rw [LinearEquiv.conj_apply_apply,LinearEquiv.symm_apply_apply,LinearMap.prodMap_apply,
    hf,hf,map_add,hi,hj]

lemma buildSplit (J : Embedding E N) (L : Data E) (t : ℝ) (ht : Good L t) :
    ∃ P Q e d g, Split L t P Q e d g := by
  let D := normalHom J L t ht
  have c (v : Std N) : Continuous (fun x => J.i x (partProj D diskSet x (J.r x v))) :=
    continuous_clm_apply.mp (embeddedProjection_cont J L t ht) v
  have c' (v : Std N) : Continuous (fun x => J.i x (partProj D diskSetᶜ x (J.r x v))) := by
    have hi : Continuous (fun x => J.i x (J.r x v)) :=
      J.ci.comp (J.cr.comp (continuous_id.prodMk (continuous_const (y := v))))
    apply (hi.sub (c v)).congr
    intro x
    exact sub_eq_of_eq_add' ((congrArg (J.i x) (complementProj D x (J.r x v)).symm).trans
      (map_add _ _ _))
  let U := imageOf J _ c (partIdem D diskSet)
  let V := imageOf J _ c' (partIdem D diskSetᶜ)
  let e := splitIso U V J (complementProj D)
  let d := partMap D diskSet U
  let g := partMap D diskSetᶜ V
  refine ⟨U.V,V.V,e,d,g,ht,⟨U.i,U.r,?_⟩,?_,?_,?_⟩
  · intro x
    constructor
    · intro v
      exact ((splitIso_apply U V J (complementProj D) x v 0).trans
        (by erw [map_zero,add_zero])).symm
    · intro v
      let f := coords U.V V.V x
      change U.r.linear x v = (f.symm (f (U.r.linear x v,V.r.linear x v))).1
      rw [LinearEquiv.symm_apply_apply]
  · intro x
    let f := (coords U.V V.V x).trans (fiberIso e x)
    let a : Module.End ℂ (U.V.Fiber x) := d.linear x
    let b : Module.End ℂ (V.V.Fiber x) := g.linear x
    have he : f.conj (a.prodMap b) = normal L t ht x :=
      conjugateSum f a b _ (U.i.linear x) (V.i.linear x)
        (splitIso_apply U V J (complementProj D) x)
        (partEq D diskSet U x) (partEq D diskSetᶜ V x)
    exact (congrArg (fun m : Module.End ℂ (E.Fiber x) => m.comp (lead L t x)) he).trans
      (normalEq L t ht x)
  · intro x z hz
    exact partBij D diskSet U x z ((normalBounds L t ht x).1 z hz)
  · intro x z hz
    exact partBij D diskSetᶜ V x z ((normalBounds L t ht x).2 z hz)

end IndexGeometry.TOP05.Pencil
end

noncomputable section
namespace IndexGeometry.TOP05.Pencil
open PencilSpec PlaneBundle Transport unitInterval
universe u
variable {X : Type u} [TopologicalSpace X] {N : ℕ}
variable {E P Q : PlaneBundle ℂ X}

/-! ### Continuous operations on the cylinder -/

def endAt (a : E.Hom E) (x : X) : Module.End ℂ (E.Fiber x) := a.linear x
def oneHom (E : PlaneBundle ℂ X) : E.Hom E := ⟨fun _ => LinearMap.id,taut _⟩
def plus (J : Embedding E N) (a b : E.Hom E) : E.Hom E :=
  ⟨fun x => endAt a x + endAt b x,pointAdd J E.proj (proj_cont E) _ _ a.continuous b.continuous⟩
def times (J : Embedding E N) (c : C(X,ℂ)) (a : E.Hom E) : E.Hom E where
  linear x := c x • endAt a x
  continuous := by
    have he : Continuous (fun p : E.Total => J.i (E.proj p)
        (c (E.proj p) • endAt a (E.proj p) (E.vector p))) := by
      simp_rw [map_smul]
      exact (c.continuous.comp (proj_cont E)).smul (J.ci.comp a.continuous)
    have h := J.cr.comp ((proj_cont E).prodMk he)
    simp only [Function.comp_def,J.left] at h
    exact h

def lifted (a : E.Hom E) : (cyl E).Hom (cyl E) where
  linear x := a.linear x.1
  continuous := by
    let V := cyl E
    let f : C(X × I,X) := ContinuousMap.fst
    apply (pull_cont E f V.proj (proj_cont V) (fun p => a.linear (f (V.proj p)) (V.vector p))).mpr
    exact hom_cont a _ _ ((pull_cont E f V.proj (proj_cont V) V.vector).mp (taut V))

def invertHom (J : Embedding E N) (a : E.Hom E) (ha : ∀ x, Function.Bijective (endAt a x)) :
    E.Iso E := by
  let A := fun x => ambientMap (J.i x) (J.r x) (endAt a x)
  have c : Continuous (fun x => Ring.inverse (A x)) := by
    apply continuousInv A (fun x => ambientUnit _ _ (J.left x) _ (ha x))
    intro v
    have ci : Continuous (fun x => J.i x (J.r x v)) :=
      J.ci.comp (J.cr.comp (continuous_id.prodMk (continuous_const (y := v))))
    exact (continuous_clm_apply.mp (represented_cont J a) v).add ((continuous_const (y := v)).sub ci)
  let b := via J J _ c
  have hb (x) (v) : b.linear x (a.linear x v) = v := by
    change J.r x (Ring.inverse (ambientMap (J.i x) (J.r x) (endAt a x))
      (J.i x (endAt a x v))) = v
    rw [ambientInv _ _ (J.left x) _ (ha x),J.left]
  refine ⟨a,b,hb,?_⟩
  intro x v
  obtain ⟨u,rfl⟩ := (ha x).2 v
  exact congrArg (a.linear x) (hb x u)

def leadingIso (J : Embedding E N) (L : Data E) (t : ℝ) (ht : Good L t) : E.Iso E :=
  invertHom J (plus J L.a (times J (ContinuousMap.const X (t : ℂ)) L.b))
    (ht.2.2 t ⟨le_rfl,ht.2.1.le⟩)

/-! ### The two stages of the clutching deformation -/

def firstTime (t : ℝ) (s : I) : ℝ := min (2*s.val) 1 * t
def secondTime (s : I) : ℝ := max 0 (2*s.val - 1)
def firstCoeff (X : Type u) [TopologicalSpace X] (t : ℝ) : C(X × I,ℂ) :=
  ⟨fun x => firstTime t x.2,by unfold firstTime; fun_prop⟩
def secondCoeff (X : Type u) [TopologicalSpace X] : C(X × I,ℂ) :=
  ⟨fun x => -(secondTime x.2 : ℂ),by unfold secondTime; fun_prop⟩

section
variable {V : Type} [AddCommGroup V] [Module ℂ V]
def stageA (a b c p : Module.End ℂ V) (t : ℝ) (s : I) :=
  (a + (firstTime t s : ℂ) • b).comp c + (-(secondTime s : ℂ)) • (1-p)
def stageB (a b c p D : Module.End ℂ V) (t : ℝ) (s : I) :=
  (b + (firstTime t s : ℂ) • a).comp c + (-(secondTime s : ℂ)) • D.comp p

lemma firstRegular (a b c p D : Module.End ℂ V) (t : ℝ) (ht : 0 ≤ t) (ht' : t < 1)
    (h : ∀ w : Circle, Function.Bijective ((w : ℂ) • a + b)) (hc : Function.Bijective c)
    (s : I) (hs : 2*s.val ≤ 1) (w : Circle) :
    Function.Bijective ((w : ℂ) • stageA a b c p t s + stageB a b c p D t s) := by
  have ht0 : 0 ≤ firstTime t s := mul_nonneg (le_min (by linarith [s.property.1]) zero_le_one) ht
  have ht1 : firstTime t s < 1 := lt_of_le_of_lt (mul_le_of_le_one_left ht (min_le_right _ _)) ht'
  have h0 : secondTime s = 0 := max_eq_left (by linarith)
  have he := (transform a b h (firstTime t s) ht0 ht1 w).comp hc
  simp only [stageA,stageB,h0,Complex.ofReal_zero,neg_zero,zero_smul,add_zero]
  rw [add_comm b]
  exact he

lemma timeEnd (t : ℝ) (s : I) (hs : 1 ≤ 2*s.val) :
    firstTime t s = t ∧ 0 ≤ secondTime s ∧ secondTime s ≤ 1 := by
  refine ⟨by rw [firstTime,min_eq_right hs,one_mul],le_max_left _ _,max_le zero_le_one ?_⟩
  linarith [s.property.2]
end

section
variable {U V W : Type} [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W]
    (a b c p D : Module.End ℂ W) (t : ℝ) (f : (U × V) ≃ₗ[ℂ] W)
    (d : Module.End ℂ U) (g : Module.End ℂ V)
    (hc : ∀ w, (a + (t : ℂ) • b) (c w) = w)
    (hD : D.comp (a + (t : ℂ) • b) = (t : ℂ) • a + b)
    (hp : ∀ u v, p (f (u,v)) = f (u,0))
    (he : f.conj (d.prodMap g) = D)

include hc hD hp he in
lemma secondAction (s : I) (hs : 1 ≤ 2*s.val) (u : U) (v : V) :
    let r := ((1-secondTime s : ℝ) : ℂ)
    stageA a b c p t s (f (u,v)) = f (u,r • v) ∧
    stageB a b c p D t s (f (u,v)) = f (r • d u,g v) := by
  have h := (timeEnd t s hs).1
  have hd (y : U) (z : V) : D (f (y,z)) = f (d y,g z) := by
    rw [← he,LinearEquiv.conj_apply_apply,LinearEquiv.symm_apply_apply]
    rfl
  have hx (w : W) : (b + (t : ℂ) • a) (c w) = D w := by
    rw [add_comm,← hD,LinearMap.comp_apply,hc]
  dsimp only
  constructor
  · rw [stageA,h,LinearMap.add_apply,LinearMap.comp_apply,hc,LinearMap.smul_apply,
      LinearMap.sub_apply,Module.End.one_apply,hp,← map_sub,← map_smul,← map_add]
    simp [Prod.smul_mk,Prod.mk_add_mk,add_smul,sub_eq_add_neg]
  · rw [stageB,h,LinearMap.add_apply,LinearMap.comp_apply,hx,LinearMap.smul_apply,
      LinearMap.comp_apply,hp,hd,hd,map_zero,← map_smul,← map_add]
    simp [Prod.smul_mk,Prod.mk_add_mk,add_smul,sub_eq_add_neg]

include hc hD hp he in
lemma secondRegular
    (hd : ∀ r : ℂ, 1 ≤ ‖r‖ → Function.Bijective (r • (1 : Module.End ℂ U) - d))
    (hg : ∀ r : ℂ, ‖r‖ ≤ 1 → Function.Bijective (r • (1 : Module.End ℂ V) - g))
    (s : I) (hs : 1 ≤ 2*s.val) (w : Circle) :
    Function.Bijective ((w : ℂ) • stageA a b c p t s + stageB a b c p D t s) := by
  let r := 1-secondTime s
  let m := (w : ℂ) • (1 : Module.End ℂ U) + (r : ℂ) • d
  let n := ((r : ℂ) * (w : ℂ)) • (1 : Module.End ℂ V) + g
  obtain ⟨_,hr,hr'⟩ := timeEnd t s hs
  have h0 : 0 ≤ r := sub_nonneg.mpr hr'
  have h1 : r ≤ 1 := sub_le_self _ hr
  have hm : Function.Bijective m := inside d hd r h0 h1 w
  have hn : Function.Bijective n := outside g hg r h0 h1 w
  have h : (w : ℂ) • stageA a b c p t s + stageB a b c p D t s = f.conj (m.prodMap n) := by
    ext y
    obtain ⟨⟨u,v⟩,rfl⟩ := f.surjective y
    obtain ⟨hA,hB⟩ := secondAction a b c p D t f d g hc hD hp he s hs u v
    rw [LinearMap.add_apply,LinearMap.smul_apply,hA,hB,← map_smul,← map_add,
      LinearEquiv.conj_apply_apply,LinearEquiv.symm_apply_apply,LinearMap.prodMap_apply,
      Prod.smul_mk,Prod.mk_add_mk,smul_smul,mul_comm (w : ℂ)]
    rfl
  rw [h]
  exact f.bijective.comp ((hm.prodMap hn).comp f.symm.bijective)
end

lemma startStage {W : Type} [AddCommGroup W] [Module ℂ W] (a b c p D l : Module.End ℂ W)
    (t : ℝ) (hc : ∀ w, c (l w) = w) :
    (stageA a b c p t 0).comp l = a ∧ (stageB a b c p D t 0).comp l = b := by
  have h : firstTime t 0 = 0 := by simp [firstTime]
  have k : secondTime 0 = 0 := by norm_num [secondTime]
  constructor <;> ext v <;> simp [stageA,stageB,h,k,hc]

section
variable (K : Embedding (cyl E) N) (L : Data E) (t : ℝ) (c : E.Iso E) (p D : E.Hom E)

def pathA : (cyl E).Hom (cyl E) :=
  plus K (compose (plus K (lifted L.a) (times K (firstCoeff X t) (lifted L.b))) (lifted c.inv))
    (times K (secondCoeff X) (plus K (oneHom _) (times K (ContinuousMap.const _ (-1)) (lifted p))))

def pathB : (cyl E).Hom (cyl E) :=
  plus K (compose (plus K (lifted L.b) (times K (firstCoeff X t) (lifted L.a))) (lifted c.inv))
    (times K (secondCoeff X) (lifted (compose D p)))

lemma pathAEq (x : X) (s : I) :
    (pathA K L t c p).linear (x,s) =
      stageA (endAt L.a x) (endAt L.b x) (endAt c.inv x) (endAt p x) t s := by
  unfold stageA
  rw [sub_eq_add_neg,← neg_one_smul ℂ (endAt p x)]
  rfl

lemma pathBEq (x : X) (s : I) :
    (pathB K L t c p D).linear (x,s) =
      stageB (endAt L.a x) (endAt L.b x) (endAt c.inv x) (endAt p x) (endAt D x) t s := rfl
end

lemma buildDeform {M : ℕ} (J : Embedding E N) (K : Embedding (cyl E) M)
    (L : Data E) (t : ℝ) (e : (P.sum Q).Iso E) (d : P.Hom P) (g : Q.Hom Q)
    (h : Split L t P Q e d g) : Deform L P Q e g := by
  obtain ⟨ht,⟨i,r,hr⟩,he,hd,hg⟩ := h
  let p := compose i r
  let D := normalHom J L t ht
  let c := leadingIso J L t ht
  let f := fun x => (coords P Q x).trans (fiberIso e x)
  have hp (x : X) (u : P.Fiber x) (v : Q.Fiber x) :
      endAt p x (f x (u,v)) = f x (u,0) := by
    change i.linear x (r.linear x (f x (u,v))) = _
    erw [(hr x).2,(hr x).1,LinearEquiv.symm_apply_apply]
  have hc (x : X) (v : E.Fiber x) :
      (endAt L.a x + (t : ℂ) • endAt L.b x) (endAt c.inv x v) = v := c.right x v
  have hD (x : X) : (endAt D x).comp (endAt L.a x + (t : ℂ) • endAt L.b x) =
      (t : ℂ) • endAt L.a x + endAt L.b x := normalEq L t ht x
  have hblock (x : X) : (f x).conj ((endAt d x).prodMap (endAt g x)) = endAt D x := by
    apply LinearMap.ext
    intro w
    obtain ⟨u,rfl⟩ := (ht.2.2 t ⟨le_rfl,ht.2.1.le⟩ x).2 w
    exact (LinearMap.congr_fun (he x) u).trans (LinearMap.congr_fun (hD x) u).symm
  let A := pathA K L t c p
  let B := pathB K L t c p D
  have hreg (y : X × I) (w : Circle) :
      Function.Bijective (BottSpec.z w • endAt A y + endAt B y) := by
    obtain ⟨x,s⟩ := y
    change Function.Bijective ((w : ℂ) •
      (show Module.End ℂ (E.Fiber x) from A.linear (x,s)) +
      (show Module.End ℂ (E.Fiber x) from B.linear (x,s)))
    unfold A B
    erw [pathAEq,pathBEq]
    rcases le_total (2*s.val) 1 with hs|hs
    · have hi : Function.Bijective (endAt c.inv x) :=
        ⟨Function.LeftInverse.injective (g := endAt c.hom x) (c.right x),
          fun v => ⟨endAt c.hom x v,c.left x v⟩⟩
      exact firstRegular _ _ _ _ _ t ht.1 ht.2.1 (L.regular x) hi s hs w
    · exact secondRegular _ _ _ _ _ t (f x) (endAt d x) (endAt g x)
        (hc x) (hD x) (hp x) (hblock x) (hd x) (hg x) s hs w
  refine ⟨⟨A,B,hreg⟩,c,?_,?_⟩
  · intro x
    have hs := startStage (endAt L.a x) (endAt L.b x) (endAt c.inv x) (endAt p x)
      (endAt D x) (endAt c.hom x) t (c.left x)
    change (A.linear (x,0)).comp (c.hom.linear x) = L.a.linear x ∧
      (B.linear (x,0)).comp (c.hom.linear x) = L.b.linear x
    unfold A B
    erw [pathAEq,pathBEq]
    exact hs
  · intro x u v
    have hs := secondAction _ _ _ _ _ t (f x) (endAt d x) (endAt g x)
      (hc x) (hD x) (hp x) (hblock x) 1 (by norm_num) u v
    have h1 : secondTime 1 = 1 := by norm_num [secondTime]
    dsimp only at hs
    rw [h1,sub_self,Complex.ofReal_zero,zero_smul,zero_smul] at hs
    change A.linear (x,1) (f x (u,v)) = f x (u,0) ∧
      B.linear (x,1) (f x (u,v)) = f x (0,g.linear x v)
    unfold A B
    erw [pathAEq,pathBEq]
    exact hs

theorem splitting : splittingType.{u} := by
  intro X _ _ _ E L t ht
  obtain ⟨N,i,r,hi,ci,cr⟩ := ambient E
  let J : Embedding E N := ⟨i,r,hi,ci,cr⟩
  obtain ⟨M,j,s,hj,cj,cs⟩ := ambient (cyl E)
  let K : Embedding (cyl E) M := ⟨j,s,hj,cj,cs⟩
  obtain ⟨P,Q,e,d,g,h⟩ := buildSplit J L t ht
  exact ⟨P,Q,e,d,g,h,buildDeform J K L t e d g h⟩

end IndexGeometry.TOP05.Pencil
end
