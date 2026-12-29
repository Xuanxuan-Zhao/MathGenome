import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN14.SpectralLoop
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN14.LaxCompatibility
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN14.LinearContinuation

open Set Metric Filter Topology
open scoped Matrix.Norms.Elementwise
namespace JointExpansions.AN14
open Compat
noncomputable section
namespace LoopI

abbrev I := unitInterval
abbrev FieldV := I → Z → V
abbrev FieldM := I → Z → M

def Evol (F : ℂ → V →L[ℂ] V) (S : Set ℂ) (f : ℂ → V) :=
  ∀ y ∈ S, HasDerivAt f (F y (f y)) y

lemma same {c : ℂ} {r : ℝ} {F : ℂ → V →L[ℂ] V} {f g : ℂ → V}
    (hc : ContinuousOn F (ball c r)) (hf : Evol F (ball c r) f)
    (hg : Evol F (ball c r) g) {x y : ℂ} (hx : x ∈ ball c r) (hy : y ∈ ball c r) :
    f x = g x ↔ f y = g y :=
  ⟨fun h => Linear.unique isOpen_ball (convex_ball _ _).isPreconnected hc hx hf hg h hy,
   fun h => Linear.unique isOpen_ball (convex_ball _ _).isPreconnected hc hy hf hg h hx⟩

lemma propagate {γ : I → ℂ} {d : I → ℝ} {F : ℂ → V →L[ℂ] V}
    {f g : I → ℂ → V} (hγ : Continuous γ) (hd : ∀ u, 0 < d u)
    (hc : ∀ u, ContinuousOn F (ball (γ u) (d u)))
    (hf : ∀ u, Evol F (ball (γ u) (d u)) (f u))
    (hg : ∀ u, Evol F (ball (γ u) (d u)) (g u))
    (he : ∀ u, ∀ᶠ a in 𝓝 u, f a (γ a) = f u (γ a) ∧ g a (γ a) = g u (γ a))
    (u : I) {x : ℂ} (hx : x ∈ ball (γ u) (d u)) :
    f 0 (γ 0) = g 0 (γ 0) ↔ f u x = g u x := by
  let R := fun a => f a (γ a) = g a (γ a)
  have loc : ∀ a ∈ (univ : Set I), ∀ᶠ b in 𝓝[univ] a, R a ↔ R b := by
    intro a _
    rw [nhdsWithin_univ]
    filter_upwards [he a,(hγ.continuousAt (x := a)).preimage_mem_nhds
      (ball_mem_nhds _ (hd a))] with b e hb
    unfold R
    rw [e.1,e.2]
    exact same (hc a) (hf a) (hg a) (mem_ball_self (hd a)) hb
  exact (isPreconnected_univ.induction₂ (fun a b => R a ↔ R b) loc
    (fun _ _ _ _ _ _ => Iff.trans) (fun _ _ _ _ => Iff.symm) (mem_univ 0) (mem_univ u)).trans
      (same (hc u) (hf u) (hg u) (mem_ball_self (hd u)) hx)

def assemble (Y : Fin 2 → FieldV) : FieldM :=
  fun u z => Matrix.of fun i j => Y j u z i

lemma action (Y : Fin 2 → FieldV) (u : I) (z : Z) (v : V) :
    (assemble Y u z).mulVec v = v 0 • Y 0 u z + v 1 • Y 1 u z := by
  ext i
  simp [assemble,Matrix.mulVec,dotProduct,Fin.sum_univ_two,mul_comm]

lemma combine {F : Z → V →L[ℂ] V} {T U : Set ℂ} {Y : Fin 2 → FieldV} {u : I}
    (h : ∀ j, Linear.Solves F T U (Y j u)) (v : V) :
    Linear.Solves F T U (fun z => (assemble Y u z).mulVec v) := by
  simp only [action]
  constructor
  · exact ((h 0).1.const_smul (v 0)).add ((h 1).1.const_smul (v 1))
  intro t ht x hx
  rw [map_add,map_smul,map_smul]
  exact ((h 0).2 t ht x hx |>.const_smul (v 0)).add ((h 1).2 t ht x hx |>.const_smul (v 1))

variable {γ : I → ℂ} {t₀ : ℂ} {r : ℝ} {U : Set ℂ}
  {F : Z → V →L[ℂ] V} {G : ℂ → V →L[ℂ] V} {C : M}

def Match (γ : I → ℂ) (T : Set ℂ) (W : FieldM) :=
  ∀ u, ∀ᶠ a in 𝓝 u, ∀ t ∈ T,
    (fun y => W a (t,y)) =ᶠ[𝓝 (γ a)] (fun y => W u (t,y))

lemma build (hr : 0 < r) (ho : IsOpen U) (hγ : Continuous γ) (hU : ∀ u, γ u ∈ U)
    (hf : DifferentiableOn ℂ F (ball t₀ r ×ˢ U))
    (hg : DifferentiableOn ℂ G (ball t₀ r)) (C : M) :
    ∃ (W : FieldM) (d : I → ℝ), W 0 (t₀,γ 0) = C ∧ Match γ (ball t₀ r) W ∧
      (∀ v, Evol G (ball t₀ r) (fun t => (W 0 (t,γ 0)).mulVec v)) ∧
      ∀ u, 0 < d u ∧ ball (γ u) (d u) ⊆ U ∧
        ∀ v, Linear.Solves F (ball t₀ r) (ball (γ u) (d u)) (fun z => (W u z).mulVec v) := by
  have ht := mem_ball_self (x := t₀) hr
  have dg : DifferentiableOn ℂ (fun z : Z => G z.2) (univ ×ˢ ball t₀ r) :=
    hg.comp differentiableOn_snd (fun _ h => h.2)
  have col (j : Fin 2) : ∃ Y : FieldV, Y 0 (t₀,γ 0) = (fun i => C i j) ∧
      Evol G (ball t₀ r) (fun t => Y 0 (t,γ 0)) ∧ Linear.Along F (ball t₀ r) U γ Y := by
    obtain ⟨b,hb,ib⟩ := Linear.disk isOpen_univ ht dg (differentiableOn_const (fun i => C i j))
    have db : Evol G (ball t₀ r) (fun t => b (0,t)) := hb.2 0 (mem_univ _)
    obtain ⟨Y,hY,iY,_⟩ := Linear.path isOpen_ball ho hf
      (show DifferentiableOn ℂ (fun t => b (0,t)) (ball t₀ r) from
        fun t h => (db t h).differentiableAt.differentiableWithinAt) hγ hU
    refine ⟨Y,(iY _ ht).trans (ib 0 (mem_univ _)),?_,hY⟩
    intro t h
    dsimp only
    rw [iY t h]
    exact (db t h).congr_of_eventuallyEq (eventually_of_mem (isOpen_ball.mem_nhds h) iY)
  choose Y init dy along using col
  have disks (u : I) : ∃ d > (0 : ℝ), ball (γ u) d ⊆ U ∧
      ∀ j, Linear.Solves F (ball t₀ r) (ball (γ u) d) (Y j u) := by
    choose a ha sub sol using fun j => (along j u).1
    refine ⟨min (a 0) (a 1),lt_min (ha 0) (ha 1),
      (ball_subset_ball (min_le_left _ _)).trans (sub 0),?_⟩
    intro j
    have le : min (a 0) (a 1) ≤ a j := by fin_cases j <;> simp
    have s := ball_subset_ball (x := γ u) le
    exact ⟨(sol j).1.mono (prod_mono_right s),fun t h x k => (sol j).2 t h x (s k)⟩
  choose d hd sub sol using disks
  refine ⟨assemble Y,d,Matrix.ext fun i j => congrFun (init j) i,?_,?_,
    fun u => ⟨hd u,sub u,combine (sol u)⟩⟩
  · intro u
    filter_upwards [eventually_all.mpr (fun j => (along j u).2)] with a ha t h
    filter_upwards [eventually_all.mpr (fun j => ha j t h)] with y hy
    exact Matrix.ext fun i j => congrFun (hy j) i
  · intro v t h
    simp only [action,map_add,map_smul]
    exact ((dy 0 t h).const_smul (v 0)).add ((dy 1 t h).const_smul (v 1))

lemma ratio {L R : ℂ → M} (hr : 0 < r) (hc : ContinuousOn G (ball t₀ r))
    (hl : ∀ v, Evol G (ball t₀ r) (fun t => (L t).mulVec v))
    (hu : ∀ t ∈ ball t₀ r, IsUnit (L t))
    (hw : ∀ v, Evol G (ball t₀ r) (fun t => (R t).mulVec v))
    (t) (ht : t ∈ ball t₀ r) : HasDerivAt (fun s => (L s)⁻¹ * R s) 0 t := by
  let K := (L t₀)⁻¹ * R t₀
  have h₀ := mem_ball_self (x := t₀) hr
  have ini : L t₀ * K = R t₀ := by
    unfold K
    rw [← mul_assoc,Matrix.mul_nonsing_inv _
      ((Matrix.isUnit_iff_isUnit_det _).mp (hu _ h₀)),one_mul]
  apply (hasDerivAt_const t K).congr_of_eventuallyEq
  filter_upwards [isOpen_ball.mem_nhds ht] with s hs
  have e : L s * K = R s := by
    apply Matrix.mulVec_injective
    funext v
    rw [← Matrix.mulVec_mulVec]
    apply (same hc (hl (K.mulVec v)) (hw v) h₀ hs).mp
    rw [Matrix.mulVec_mulVec,ini]
  rw [← e,← mul_assoc,Matrix.nonsing_inv_mul _
    ((Matrix.isUnit_iff_isUnit_det _).mp (hu _ hs)),one_mul]

variable {q p : ℂ → ℂ} {d : I → ℝ}

lemma preserve (hγ : Continuous γ) (hd : ∀ u, 0 < d u)
    (Y : FieldV)
    (he : ∀ u, ∀ᶠ a in 𝓝 u, ∀ s ∈ ball t₀ r, Y a (s,γ a) = Y u (s,γ a))
    (hs : ∀ u, ∀ z ∈ ball t₀ r ×ˢ ball (γ u) (d u),
      Spectral q p (Y u) z ∧ laxCurvatureI q p z.2 z.1 = 0)
    (hi : Evol (fun s => op (B q p (s,γ 0))) (ball t₀ r) (fun s => Y 0 (s,γ 0)))
    (t : ℂ) (ht : t ∈ ball t₀ r) (u : I) (x : ℂ) (hx : x ∈ ball (γ u) (d u)) :
    HasDerivAt (fun s => Y u (s,x)) (op (B q p (t,x)) (Y u (t,x))) t := by
  let H := fun y => op (A q p (t,y))
  let f := fun a y => defect q p (Y a) (t,y)
  have hc (a) : ContinuousOn H (ball (γ a) (d a)) := by
    intro y hy
    exact (((regular (hs a (t,y) ⟨ht,hy⟩).1.1).1.diff.continuousAt).comp
      (f := fun w => (t,w)) (show ContinuousAt (fun w => (t,w)) y by fun_prop)).continuousWithinAt
  have hf (a) : Evol H (ball (γ a) (d a)) (f a) := by
    intro y hy
    have h := defect_deriv (q := q) (p := p) (W := Y a) (t := t) (x := y)
      (eventually_of_mem ((isOpen_ball.prod isOpen_ball).mem_nhds
        (show (t,y) ∈ ball t₀ r ×ˢ ball (γ a) (d a) from ⟨ht,hy⟩))
        (fun z hz => (hs a z hz).1))
    rw [(hs a (t,y) ⟨ht,hy⟩).2,Matrix.zero_mulVec,sub_zero] at h
    exact h
  have hg (a) : Evol H (ball (γ a) (d a)) (fun _ => 0) := by
    intro y _
    simp only [map_zero]
    exact hasDerivAt_const y _
  have matchF (a) : ∀ᶠ b in 𝓝 a, f b (γ b) = f a (γ b) ∧ (0 : V) = 0 := by
    filter_upwards [he a] with b hb
    have e : (fun s => Y b (s,γ b)) =ᶠ[𝓝 t] fun s => Y a (s,γ b) :=
      eventually_of_mem (isOpen_ball.mem_nhds ht) hb
    simp only [f,defect,dt,e.deriv_eq,hb t ht,and_self]
  have ini : f 0 (γ 0) = 0 := sub_eq_zero.mpr (hi t ht).deriv
  have eq : defect q p (Y u) (t,x) = 0 :=
    (propagate (g := fun _ _ => 0) hγ hd hc hf hg matchF u hx).mp ini
  rw [← sub_eq_zero.mp eq]
  exact time (hs u (t,x) ⟨ht,hx⟩).1.2.1

lemma invertible (hr : 0 < r) (hγ : Continuous γ) (hd : ∀ u, 0 < d u)
    (W : FieldM) (he : Match γ (ball t₀ r) W)
    (hc : ContinuousOn G (ball t₀ r))
    (hi : ∀ v, Evol G (ball t₀ r) (fun s => (W 0 (s,γ 0)).mulVec v))
    (hu : IsUnit (W 0 (t₀,γ 0)))
    {t : ℂ} (ht : t ∈ ball t₀ r) {H : ℂ → V →L[ℂ] V}
    (hH : ∀ u, ContinuousOn H (ball (γ u) (d u)))
    (hs : ∀ v u, Evol H (ball (γ u) (d u)) (fun x => (W u (t,x)).mulVec v))
    (u : I) {x : ℂ} (hx : x ∈ ball (γ u) (d u)) : IsUnit (W u (t,x)) := by
  apply Matrix.mulVec_injective_iff_isUnit.mp
  intro v w h
  apply Matrix.mulVec_injective_iff_isUnit.mpr hu
  apply (same hc (hi v) (hi w) (mem_ball_self hr) ht).mpr
  apply (propagate hγ hd hH (hs v) (hs w) _ u hx).mpr h
  intro a
  filter_upwards [he a] with b hb
  rw [show W b (t,γ b) = W a (t,γ b) from (hb t ht).eq_of_nhds]
  exact ⟨rfl,rfl⟩

end LoopI
open LoopI

set_option maxHeartbeats 1200000 in
theorem spectralLoopI : Specs.JointExpansions.AN14.spectralLoopIType := by
  intro q p D γ t₀ C ho reg compat hγ loop trace hC
  have flat := (laxCompatibilityI ho reg).mp compat
  have sub : ({t₀} : Set ℂ) ×ˢ range γ ⊆ D := by
    rintro ⟨t,x⟩ ⟨ht,hx⟩
    change t = t₀ at ht
    change x ∈ range γ at hx
    obtain ⟨u,rfl⟩ := hx
    subst t
    exact trace u
  obtain ⟨T,U,oT,oU,mT,mU,boxD⟩ :=
    generalized_tube_lemma isCompact_singleton (isCompact_range hγ) ho sub
  obtain ⟨r,hr,sr⟩ := Metric.isOpen_iff.mp oT t₀ (mT (mem_singleton t₀))
  have hu (u) : γ u ∈ U := mU (mem_range_self u)
  have inc : ball t₀ r ×ˢ U ⊆ D := (prod_mono_left sr).trans boxD
  let F := fun z => op (A q p z)
  let G := fun t => op (B q p (t,γ 0))
  have df : DifferentiableOn ℂ F (ball t₀ r ×ˢ U) :=
    fun z h => (regular (q := q) (p := p) (z := z) (reg z (inc h))).1.diff.differentiableWithinAt
  have dg : DifferentiableOn ℂ G (ball t₀ r) := by
    intro t ht
    have h : Ordinary q p (t,γ 0) := reg _ (inc ⟨ht,hu 0⟩)
    exact ((regular h).2.diff.comp (f := fun s => (s,γ 0)) t (by fun_prop)).differentiableWithinAt
  obtain ⟨W,d,init,matchW,hi,sol⟩ := build hr oU hγ hu df dg C
  have hd (u) := (sol u).1
  have inside (u) : ball t₀ r ×ˢ ball (γ u) (d u) ⊆ D :=
    (prod_mono_right (sol u).2.1).trans inc
  have spec (v : V) (u) (z : Z) (hz : z ∈ ball t₀ r ×ˢ ball (γ u) (d u)) :
      Spectral q p (fun w => (W u w).mulVec v) z ∧ laxCurvatureI q p z.2 z.1 = 0 :=
    ⟨⟨reg z (inside u hz),((sol u).2.2 v).1.differentiableAt
      ((isOpen_ball.prod isOpen_ball).mem_nhds hz),((sol u).2.2 v).2 _ hz.1 _ hz.2⟩,
      flat z (inside u hz)⟩
  have dtW (v : V) := preserve (q := q) (p := p) hγ hd
    (fun u z => (W u z).mulVec v) (by
      intro u
      filter_upwards [matchW u] with a ha t ht
      exact congrArg (fun m : M => m.mulVec v) (ha t ht).eq_of_nhds)
    (spec v) (hi v)
  have units (t) (ht : t ∈ ball t₀ r) (u) (x) (hx : x ∈ ball (γ u) (d u)) :
      IsUnit (W u (t,x)) := by
    apply LoopI.invertible hr hγ hd W matchW dg.continuousOn hi (by rwa [init])
      ht (H := fun y => F (t,y)) _ _ u hx
    · intro a
      exact df.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
        (fun _ h => ⟨ht,(sol a).2.1 h⟩)
    · exact fun v a => ((sol a).2.2 v).2 t ht
  refine ⟨r,W,hr,init,fun u => ⟨⟨d u,hd u,inside u,?_⟩,matchW u⟩,?_⟩
  · rintro ⟨t,x⟩ hz
    exact ⟨units t hz.1 u x hz.2,fun v =>
      ⟨(spec v u (t,x) hz).1.2.1,(spec v u (t,x) hz).1.2.2,dtW v t hz.1 u x hz.2⟩⟩
  · apply ratio (L := fun t => W 0 (t,γ 0)) (R := fun t => W 1 (t,γ 0))
      hr dg.continuousOn hi (fun t ht => units t ht 0 _ (mem_ball_self (hd 0)))
    intro v t ht
    exact dtW v t ht 1 (γ 0) (by rw [loop]; exact mem_ball_self (hd 1))

end
end JointExpansions.AN14
