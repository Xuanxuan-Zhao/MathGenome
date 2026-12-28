import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.C5_3
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DDoubles
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

noncomputable section
namespace JointTopology.WhitneySphere
open Matrix DoubleData
variable {m : ℕ}

lemma dw (p u : ℝ × V m) :
    fderiv ℝ w p u = (u.2, p.1 • u.2 + u.1 • p.2) := by
  have a := hasFDerivAt_fst (𝕜 := ℝ) (p := p)
  have b := hasFDerivAt_snd (𝕜 := ℝ) (p := p)
  exact congrArg (fun L : (ℝ × V m) →L[ℝ] (V m × V m) => L u) (b.prodMk (a.smul b)).fderiv

lemma dr (p u : ℝ × V m) :
    fderiv ℝ radiusSq p u =
      p.1 * u.1 + p.1 * u.1 + ∑ i, (p.2 i * u.2 i + p.2 i * u.2 i) := by
  have a := hasFDerivAt_fst (𝕜 := ℝ) (p := p)
  have b := hasFDerivAt_snd (𝕜 := ℝ) (p := p)
  have c := fun i : Fin m => (hasFDerivAt_apply (𝕜 := ℝ) i p.2).comp p b
  have d := HasFDerivAt.fun_sum (u := Finset.univ) fun i _ => (c i).mul (c i)
  have h := (a.mul a).add d
  simp only [Function.comp_def] at h
  unfold radiusSq
  refine (congrArg (fun L : (ℝ × V m) →L[ℝ] ℝ => L u) h.fderiv).trans ?_
  simp

private lemma cancel (p : ℝ × V m) (hp : p ∈ sphere m) (s : ℝ)
    (h : s • p.2 = 0) (ht : p.1 * s = 0) : s = 0 := by
  rcases smul_eq_zero.mp h with hs|hx
  · exact hs
  rcases mul_eq_zero.mp ht with ht|hs
  · simp [sphere, radiusSq, hx, ht] at hp
  exact hs

theorem immersion : immersionType := by
  intro m _
  refine ⟨by unfold radiusSq; fun_prop, by unfold w; fun_prop, ?_⟩
  intro p hp
  constructor
  · intro y
    refine ⟨(y / 2) • p, ?_⟩
    have e : fderiv ℝ radiusSq p p = 2 := by
      rw [dr, Finset.sum_add_distrib]
      change radiusSq p = 1 at hp
      unfold radiusSq at hp
      linarith
    rw [map_smul, e, smul_eq_mul]
    ring
  · rintro u hu v hv h
    have e : u - v = 0 := by
      have ht : fderiv ℝ radiusSq p (u-v) = 0 := by
        rw [map_sub, show fderiv ℝ radiusSq p u = 0 from hu,
          show fderiv ℝ radiusSq p v = 0 from hv, sub_zero]
      have hw : fderiv ℝ w p (u-v) = 0 := by rw [map_sub, h, sub_self]
      rw [dw, Prod.mk_eq_zero] at hw
      rw [dr] at ht
      simp only [hw.1, Pi.zero_apply, mul_zero, add_zero, Finset.sum_const_zero] at ht
      exact Prod.ext (cancel p hp _ (by simpa [hw.1] using hw.2) (by linarith)) hw.1
    exact sub_eq_zero.mp e

private lemma pole (t : ℝ) (h : (t, (0 : V m)) ∈ sphere m) :
    t = 1 ∨ t = -1 := by
  apply eq_or_eq_neg_of_sq_eq_sq
  simpa [sphere, radiusSq, sq] using h

theorem uniqueDouble : doubleType := by
  intro m _
  refine ⟨by simp [sphere, radiusSq], by simp [sphere, radiusSq],
    by norm_num [DoublePair, w], by simp [w], ?_⟩
  rintro ⟨t,x⟩ hp ⟨r,y⟩ hq ⟨hne,he⟩
  simp only [w, Prod.mk.injEq] at he
  obtain ⟨rfl,he⟩ := he
  have hx : x = 0 := by
    have e : (t-r) • x = 0 := by rw [sub_smul, he, sub_self]
    exact (smul_eq_zero.mp e).resolve_left fun h => hne (by rw [sub_eq_zero.mp h])
  subst x
  rcases pole t hp with rfl|rfl <;> rcases pole r hq with rfl|rfl <;> simp_all

private lemma graphAt (t : ℝ) :
    sheet (t, (0 : V m)) = {y | y.2 = t • y.1} := by
  ext y
  constructor
  · rintro ⟨u,_,rfl⟩
    simp [dw]
  · intro h
    change y.2 = t • y.1 at h
    exact ⟨(0,y.1), by simp [tangent, dr], by simp [dw, ← h]⟩

theorem transverse : transverseType := by
  intro m _
  dsimp only
  rw [graphAt, graphAt]
  simp only [one_smul, neg_smul]
  refine ⟨trivial, trivial, ?_⟩
  rintro ⟨x,y⟩
  let a := (2:ℝ)⁻¹ • (x+y)
  let b := (2:ℝ)⁻¹ • (x-y)
  refine ⟨((a,a),(b,-b)), ⟨rfl, rfl, ?_⟩, ?_⟩
  · ext i <;> simp [a,b] <;> ring
  · rintro ⟨⟨u,v⟩,⟨r,s⟩⟩ ⟨hv,hs,h⟩
    change v = u at hv
    change s = -r at hs
    subst v s
    change (u+r,u + -r) = (x,y) at h
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
    ext i <;> simp [a,b] <;> ring

theorem poleFrames : poleFramesType := by
  intro m _
  constructor
  · intro t ht
    ext u
    rcases pole t ht with rfl|rfl <;>
      simp [tangent, dr]
  · intro P Q
    simp [normalFrame, det_fromBlocks_zero₂₁]

private lemma joined (P Q : Sq m) :
    joinFrames (frame 1 P) (frame (-1) Q) = fromBlocks P Q P (-Q) := by
  ext i j
  cases i <;> cases j <;> simp [joinFrames, frame, dw, fromBlocks]

private lemma detJoined (P Q : Sq m) :
    (joinFrames (frame 1 P) (frame (-1) Q)).det =
      (-2 : ℝ)^m * (P.det * Q.det) := by
  let I : Sq m := 1
  let Z : Sq m := 0
  have e : fromBlocks P Q P (-Q) =
      fromBlocks I I I (-I) * fromBlocks P Z Z Q := by
    simp [fromBlocks_multiply, I, Z]
  have d : -I - I * I = (-2 : ℝ) • I := by
    rw [show I * I = I from Matrix.one_mul _, neg_smul, two_smul, neg_add, sub_eq_add_neg]
  rw [joined, e, det_mul, det_fromBlocks_zero₂₁, det_fromBlocks_one₁₁, d, det_smul]
  simp [I]

private lemma ambientJoin (C : Ambient m) (A B : Block m) :
    joinFrames (C * A) (C * B) = C * joinFrames A B := by
  ext i j
  cases j <;> simp [joinFrames, Matrix.mul_apply]

private lemma negSign (x y : ℝ) (hy : y < 0) :
    Real.sign (x*y) = -Real.sign x := by
  rcases lt_trichotomy x 0 with h|rfl|h
  · rw [Real.sign_of_neg h, Real.sign_of_pos (mul_pos_of_neg_of_neg h hy), neg_neg]
  · simp
  · rw [Real.sign_of_pos h, Real.sign_of_neg (mul_neg_of_pos_of_neg h hy)]

private lemma compareFrames (hm : Even m) (P Q : Sq m) (h : P.det * Q.det < 0)
    (C : Ambient m) :
    orderedSign (C * frame 1 P) (C * frame (-1) Q) = -Real.sign C.det := by
  unfold orderedSign
  rw [ambientJoin, det_mul, detJoined, hm.neg_pow]
  exact negSign _ _ (mul_neg_of_pos_of_neg (by positivity) h)

theorem sign : signType := by
  intro m hm he
  constructor
  · let j : Fin m := ⟨0, hm⟩
    refine ⟨1, diagonal (fun i => if i = j then -1 else 1), ?_⟩
    simp [det_diagonal]
  intro P Q h C hc
  dsimp only
  refine ⟨?_, compareFrames he P Q h C, DDoubles.orderedSign_even _ _ he, ?_⟩
  · rw [compareFrames he P Q h C]
    rcases Real.sign_apply_eq_of_ne_zero _ hc with e|e <;> simp [e]
  · intro R hr
    rw [compareFrames he P Q h, compareFrames he P Q h, det_mul, negSign _ _ hr]

end JointTopology.WhitneySphere
