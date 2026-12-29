import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.C07_09
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ01.C07_08
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ01.ReducedConstraints

noncomputable section
namespace FourVolumes.EQ01.C07_09
open Forms ReducedConstraints.Spec
open scoped InnerProductSpace

variable {V Q : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup Q] [InnerProductSpace ℝ Q]
  {a : Coupling V V} {b : Coupling V Q}

private lemma restrictNorm (K : Submodule ℝ V) (f : V →L[ℝ] ℝ) :
    ‖f.comp K.subtypeL‖ ≤ ‖f‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x => f.le_opNorm x.val

private lemma sameBlock (hi : Function.Injective (restricted (kernel b) a))
    (v u : V) (q p : Q) :
    block a b (v,q) = block a b (u,p) ↔
      v = u ∧ (nullSpace b).mkQ q = (nullSpace b).mkQ p := by
  change (a v + transpose b q, b v) = (a u + transpose b p, b u) ↔ _
  rw [Prod.mk.injEq, Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq]
  constructor
  · rintro ⟨h,hb⟩
    let k : kernel b := ⟨v-u, show b (v-u) = 0 by rw [map_sub, hb, sub_self]⟩
    have hk : restricted (kernel b) a k = 0 := by
      ext z
      have hz : b z = 0 := z.property
      have ht : a v z + b z q = a u z + b z p := DFunLike.congr_fun h z.val
      change a (v-u) z = 0
      rw [map_sub, sub_apply]
      simpa [hz] using (sub_eq_zero.mpr ht)
    have hv : v = u := sub_eq_zero.mp (congrArg Subtype.val (hi (hk.trans (map_zero _).symm)))
    subst v
    refine ⟨rfl, show transpose b (q-p) = 0 from ?_⟩
    rw [map_sub, sub_eq_zero]
    exact add_left_cancel h
  · rintro ⟨rfl,h⟩
    change transpose b (q-p) = 0 at h
    rw [map_sub, sub_eq_zero] at h
    exact ⟨by rw [h], rfl⟩

private lemma inverseBound {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (E : X ≃L[ℝ] (X →L[ℝ] ℝ)) (k : X) {d : ℝ} (hd : ‖E k‖ ≤ d) :
    ‖k‖ ≤ Spec.inverseNorm E * d := by
  simpa [Spec.inverseNorm] using
    (E.symm.toContinuousLinearMap.le_opNorm (E k)).trans
      (mul_le_mul_of_nonneg_left hd (norm_nonneg _))

private lemma estimates (E : kernel b ≃L[ℝ] (kernel b →L[ℝ] ℝ))
    (he : ⇑E = ⇑(restricted (kernel b) a))
    (hk : kernel (reduced b) = kernel b)
    {R} (hr : C07_06.Spec.Lifts (reduced b) R)
    (u : V) (p : (nullSpace b)ᗮ) (f : V →L[ℝ] ℝ) (g : Q →L[ℝ] ℝ)
    (hf : a u + transpose b p.val = f) (hg : b u = g)
    (M : ℝ) (hm : ‖a‖ ≤ M) :
    ‖u‖ ≤ ‖R‖ * ‖g‖ + Spec.inverseNorm E *
      (‖f‖ + M * ‖R‖ * ‖g‖) ∧ ‖p‖ ≤ ‖R‖ * (‖f‖ + M * ‖u‖) := by
  have bound (x : V) : ‖f - a x‖ ≤ ‖f‖ + M * ‖x‖ :=
    (norm_sub_le _ _).trans (add_le_add le_rfl
      ((a.le_opNorm x).trans (mul_le_mul_of_nonneg_right hm (norm_nonneg _))))
  constructor
  · let d := g.comp (nullSpace b)ᗮ.subtypeL
    let x : V := R d
    have hx : ‖x‖ ≤ ‖R‖ * ‖g‖ := (R.le_opNorm d).trans
      (mul_le_mul_of_nonneg_left (restrictNorm _ g) (norm_nonneg _))
    have hmem : u - x ∈ kernel b := by
      rw [← hk]
      change reduced b (u-x) = 0
      have hu : reduced b u = d := congrArg
        (fun l : Q →L[ℝ] ℝ => l.comp (nullSpace b)ᗮ.subtypeL) hg
      rw [map_sub, hu, show reduced b x = d from hr d, sub_self]
    let k : kernel b := ⟨u-x,hmem⟩
    have hE : E k = (f - a x).comp (kernel b).subtypeL := by
      rw [he]
      apply ContinuousLinearMap.ext
      intro z
      change a (u-x) z = (f - a x) z
      rw [map_sub, sub_apply, sub_apply, ← hf, add_apply, transpose_apply,
        show constraint b z = 0 from z.property]
      simp
    have hn : ‖k‖ ≤ Spec.inverseNorm E * (‖f‖ + M * ‖R‖ * ‖g‖) := by
      apply inverseBound
      rw [hE, mul_assoc M]
      exact (restrictNorm _ _).trans ((bound x).trans (add_le_add le_rfl
        (mul_le_mul_of_nonneg_left hx ((norm_nonneg a).trans hm))))
    exact (show ‖u‖ ≤ ‖x‖ + ‖u-x‖ by
      simpa using norm_add_le x (u-x)).trans (add_le_add hx hn)
  · obtain ⟨l,hl,hlp⟩ := exists_dual_vector'' ℝ p
    have h : transpose b p.val = f - a u := by rw [← hf, add_comm, add_sub_cancel_right]
    calc
      ‖p‖ = ‖l p‖ := by rw [hlp]; simp
      _ = ‖transpose b p.val (R l)‖ := congrArg norm (DFunLike.congr_fun (hr l) p).symm
      _ ≤ _ := (transpose b p.val).le_opNorm _
      _ ≤ _ := by
        rw [h, mul_comm ‖R‖]
        exact mul_le_mul (bound u) ((R.le_opNorm l).trans
          (mul_le_of_le_one_right (norm_nonneg _) hl)) (norm_nonneg _)
          ((norm_nonneg _).trans (bound u))

private lemma solveIso {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {T : X →L[ℝ] Y}
    (h : C07_08.Spec.IsIso T) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ y, ∃ x, T x = y ∧ ‖x‖ ≤ D * ‖y‖ := by
  obtain ⟨e,he⟩ := h
  refine ⟨_, norm_nonneg e.symm.toContinuousLinearMap, fun y =>
    ⟨e.symm y, ?_, e.symm.toContinuousLinearMap.le_opNorm y⟩⟩
  rw [← he, e.apply_symm_apply]

theorem redundant : Spec.redundant := by
  intro V Q _ _ _ _ _ _ a b hc E he
  let N := nullSpace b
  obtain ⟨hr,hs,hk⟩ := ReducedConstraints.reduction b hc
  obtain ⟨eqv,heqv⟩ := ReducedConstraints.representatives b
  obtain ⟨lift,_,onto,_⟩ := C07_06.infSup (reduced b)
  obtain ⟨β,hβ,hl⟩ := onto.mpr hs
  obtain ⟨R,hR,_⟩ := (lift β hβ).mp hl
  have iso := (C07_08.exactTest a (reduced b)).mpr ⟨hs, by rw [hk]; exact ⟨E,he⟩⟩
  obtain ⟨D,hD,solve⟩ := solveIso iso
  refine ⟨R,hR,?_,D+D,add_nonneg hD hD,?_⟩
  · intro h
    apply ContinuousLinearMap.ext
    intro l
    have hz : l = 0 := ContinuousLinearMap.ext fun p => by
      rw [h.elim p 0, map_zero]; rfl
    rw [hz,map_zero]
    rfl
  intro f g
  let d := g.comp Nᗮ.subtypeL
  obtain ⟨⟨u,p⟩,hsol,hn⟩ := solve (f,d)
  have hf : a u + transpose b p.val = f := congrArg Prod.fst hsol
  have hu : reduced b u = d := congrArg Prod.snd hsol
  have full (hg : g ∈ annihilator N) : b u = g := by
    obtain ⟨v,hv⟩ := (show g ∈ (constraint b).range by rw [hr]; exact hg)
    have hv' : reduced b v = d := congrArg
      (fun l : Q →L[ℝ] ℝ => l.comp Nᗮ.subtypeL) hv
    have hm : u - v ∈ kernel b := by
      change u - v ∈ Forms.Spec.kernel b
      rw [← hk]
      change reduced b (u-v) = 0
      rw [map_sub,hu,hv',sub_self]
    change b (u-v) = 0 at hm
    rw [map_sub,sub_eq_zero] at hm
    exact hm.trans hv
  refine ⟨⟨?_,fun hg => ⟨(u,p.val),Prod.ext hf (full hg)⟩⟩,?_⟩
  · rintro ⟨x,hx⟩
    rw [← hr]
    exact ⟨x.1,congrArg Prod.snd hx⟩
  intro hg
  have sol : block a b (u,p.val) = (f,g) := Prod.ext hf (full hg)
  have hp : ‖N.mkQ p.val‖ = ‖p‖ := (congrArg norm (heqv p)).symm.trans
    (eqv.symm.norm_map p)
  refine ⟨u,p,sol,?_,hp,?_,estimates E he hk hR u p f g hf (full hg),fun h => h.elim _ _⟩
  · intro v q
    rw [← sol]
    exact sameBlock (a := a) (b := b) (by rw [← he]; exact E.injective) v u q p.val
  · rw [hp, add_mul]
    change max ‖u‖ ‖p‖ ≤ D * max ‖f‖ ‖d‖ at hn
    have h := hn.trans (mul_le_mul_of_nonneg_left (max_le
      (le_add_of_nonneg_right (norm_nonneg g))
      ((restrictNorm Nᗮ g).trans (le_add_of_nonneg_left (norm_nonneg f)))) hD)
    exact add_le_add ((le_max_left _ _).trans h) ((le_max_right _ _).trans h)

end FourVolumes.EQ01.C07_09
