import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.KuCubeSigns

noncomputable section
open JointGeometry.Spectra.Specs CategoryTheory.Limits
open scoped unitInterval
namespace IndexGeometry.TOP05.KuCubeSigns
universe u
open OrthogonalSpec BottDiagonalMapSpec BottDiagonalProductSpec ConnectiveSpec

private def center (x : I) : ℝ := 2*x.val-1
private def clip (x : ℝ) : I := Set.projIcc 0 1 zero_le_one ((x+1)/2)

private lemma clip_center (x : I) : clip (center x) = x := by
  unfold clip center
  rw [show (2*x.val-1+1)/2 = x.val by ring, Set.projIcc_of_mem zero_le_one x.property]

private lemma clip_neg (x : I) : clip (-center x) = unitInterval.symm x := by
  rw [show -center x = center (unitInterval.symm x) by
    unfold center; rw [unitInterval.coe_symm_eq]; ring, clip_center]

private lemma interior {x : ℝ} (h : ¬(clip x = 0 ∨ clip x = 1)) : |x| < 1 := by
  rw [abs_lt]
  constructor
  · by_contra! e
    exact h (.inl (Set.projIcc_of_le_left zero_le_one (by linarith : (x+1)/2 ≤ 0)))
  · by_contra! e
    exact h (.inr (Set.projIcc_of_right_le zero_le_one (by linarith : 1 ≤ (x+1)/2)))

private lemma combine {a b u v : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hs : a+b=1)
    (hu : |u| < 1) (hv : |v| < 1) : |a*u + b*v| < 1 := by
  apply lt_of_le_of_lt (abs_add_le _ _)
  rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
  calc
    _ ≤ a * max |u| |v| + b * max |u| |v| :=
      add_le_add (mul_le_mul_of_nonneg_left (le_max_left ..) ha)
        (mul_le_mul_of_nonneg_left (le_max_right ..) hb)
    _ < 1 := by rw [← add_mul, hs, one_mul]; exact max_lt hu hv

private lemma denom (t : I) : (1-t.val)^2+t.val^2 ≠ 0 := by
  nlinarith [sq_nonneg (2*t.val-1)]

private def first (t x y : I) := ((1-t.val)*center y-t.val*center x)/((1-t.val)^2+t.val^2)
private def second (t x y : I) := ((1-t.val)*center x+t.val*center y)/((1-t.val)^2+t.val^2)

private lemma faces (t x y : I) (h : (x=0 ∨ x=1) ∨ (y=0 ∨ y=1)) :
    (clip (first t x y) = 0 ∨ clip (first t x y) = 1) ∨
    (clip (second t x y) = 0 ∨ clip (second t x y) = 1) := by
  by_contra bad
  have hu := interior (mt Or.inl bad)
  have hv := interior (mt Or.inr bad)
  have hd := denom t
  rcases h with h|h
  · have hx := combine (sub_nonneg.mpr t.property.2) t.property.1 (sub_add_cancel ..)
      hv (show |-first t x y| < 1 by rwa [abs_neg])
    rw [show (1-t.val)*second t x y+t.val * -first t x y = center x by
      unfold second first; field_simp; ring] at hx
    rcases h with rfl|rfl <;> norm_num [center] at hx
  · have hy := combine (sub_nonneg.mpr t.property.2) t.property.1 (sub_add_cancel ..) hu hv
    rw [show (1-t.val)*first t x y+t.val * second t x y = center y by
      unfold second first; field_simp; ring] at hy
    rcases h with rfl|rfl <;> norm_num [center] at hy

variable {p : ℕ} {X : BasedSpace.{u}}

/-- Interpolate from a swap to a reflection. Before clipping, the inverse
linear map has rows of absolute sum one, so interior points pull back to
interior points. -/
private def turn (i j : Fin p) (t : I) (w : Fin p → I) (k : Fin p) : I :=
  if k = i then clip (first t (w i) (w j))
  else if k = j then clip (second t (w i) (w j)) else w k

private lemma turn_cont (i j : Fin p) :
    Continuous (fun z : I × (Fin p → I) => turn i j z.1 z.2) := by
  apply continuous_pi
  intro k
  unfold turn
  split_ifs
  · unfold clip first center
    apply continuous_projIcc.comp
    fun_prop (disch := exact fun z => denom z.1)
  · unfold clip second center
    apply continuous_projIcc.comp
    fun_prop (disch := exact fun z => denom z.1)
  · fun_prop

private lemma turn_boundary {i j : Fin p} (h : i ≠ j) (t : I) (w : Fin p → I)
    (hw : w ∈ Cube.boundary (Fin p)) : turn i j t w ∈ Cube.boundary (Fin p) := by
  obtain ⟨k,hk⟩ := hw
  by_cases e : k = i ∨ k = j
  · have a : (w i=0 ∨ w i=1) ∨ (w j=0 ∨ w j=1) := by
      rcases e with rfl|rfl
      · exact .inl hk
      · exact .inr hk
    rcases faces t _ _ a with b|b
    · exact ⟨i, by simpa [turn] using b⟩
    · exact ⟨j, by simpa [turn,h.symm] using b⟩
  · exact ⟨k, by simpa [turn, (not_or.mp e).1, (not_or.mp e).2] using hk⟩

private abbrev q (x : CubicalLoop p X) : HomotopyGroup (Fin p) X X.point := ⟦x⟧

private lemma swap_inv [NeZero p] {i j : Fin p} (h : i ≠ j) (x y : CubicalLoop p X)
    (e : ∀ w, y w = x (w ∘ Equiv.swap i j)) : q y = (q x)⁻¹ := by
  rw [HomotopyGroup.inv_spec (i := i) (p := x)]
  apply Quotient.sound
  change GenLoop.Homotopic y (GenLoop.symmAt i x)
  refine ⟨{ toFun := fun z => x (turn i j z.1 z.2)
            continuous_toFun := x.val.continuous.comp (turn_cont i j)
            map_zero_left := ?_
            map_one_left := ?_
            prop' := ?_ }⟩
  · intro w
    change x (turn i j 0 w) = y w
    rw [e]
    apply congrArg x
    funext k
    by_cases a : k = i
    · subst k; simp [turn,first,clip_center]
    by_cases b : k = j
    · subst k; simp [turn,second,clip_center,h.symm]
    simp [turn,a,b,Equiv.swap_apply_of_ne_of_ne a b]
  · intro w
    change x (turn i j 1 w) = x (fun k => if k = i then unitInterval.symm (w i) else w k)
    apply congrArg x
    funext k
    by_cases a : k = i
    · subst k; simp [turn,first,clip_neg]
    by_cases b : k = j
    · subst k; simp [turn,second,clip_center,h.symm]
    simp [turn,a,b]
  · intro t w hw
    exact (x.property _ (turn_boundary h t w hw)).trans (y.property w hw).symm

theorem orientation : KuCubeSignsSpec.orientation.{u} := by
  intro X p hp s x y e
  change q y = if s.sign = 1 then q x else (q x)⁻¹
  induction s using Equiv.Perm.swap_induction_on generalizing y with
  | one =>
    have h : y = x := GenLoop.ext _ _ e
    simp [h]
  | swap_mul s i j h ih =>
    let z : CubicalLoop p X :=
      ⟨⟨fun t => x (t ∘ s), x.val.continuous.comp (show Continuous
        (fun t : Fin p → I => t ∘ s) by unfold Function.comp; fun_prop)⟩, by
          intro t ht
          obtain ⟨k,hk⟩ := ht
          apply x.property
          exact ⟨s.symm k, by simpa using hk⟩⟩
    rw [swap_inv h z y (fun t => e t), ih z (fun _ => rfl), map_mul,
      Equiv.Perm.sign_swap h]
    have hn : (-1 : ℤˣ) ≠ 1 := by decide
    rcases Int.units_eq_one_or s.sign with a|a <;> simp [a, hn]

private lemma cast_sign (S : Seq.{0}) {k n l m : ℕ} (hk : k=l) (hn : n=m)
    (s : Equiv.Perm (Fin (n+2))) (x y : CubeAt S k n) (e : ∀ t, y t = x (t ∘ s)) :
    Additive.ofMul (q (X := S.obj.stage l) (p := m+2)
      (cast (congrArg₂ (fun a b => ↥(CubeAt S a b)) hk hn) y)) =
    (s.sign : ℤ) • Additive.ofMul (q (X := S.obj.stage l) (p := m+2)
      (cast (congrArg₂ (fun a b => ↥(CubeAt S a b)) hk hn) x)) := by
  subst l m
  have ho := orientation (S.obj.stage k) (n+2) s x y e
  change q y = if s.sign = 1 then q x else (q x)⁻¹ at ho
  change Additive.ofMul (q y) = (s.sign : ℤ) • Additive.ofMul (q x)
  rw [ho]
  have hn1 : (-1 : ℤˣ) ≠ 1 := by decide
  rcases Int.units_eq_one_or s.sign with a|a <;> simp [a, hn1]

theorem stable : KuCubeSignsSpec.stable := by
  intro M d k n h s x y e
  suffices H : cls (spectrum M.a M.v) d h y =
      (s.sign : ℤ) • cls (spectrum M.a M.v) d h x from
    ⟨H, by rw [H]; exact (map_zsmul (M.c d) (s.sign : ℤ) (cls (spectrum M.a M.v) d h x)).trans (smul_eq_mul _ _)⟩
  unfold cls
  dsimp only
  let S := spectrum M.a M.v
  let i := k - tailStart d
  have hk : k = tailStart d + i := by unfold i tailStart; omega
  have hn : n = excessDegree d + i := by unfold i tailStart excessDegree; omega
  let f := (colimit.ι (stablePiDiagram S.obj d) i).hom
  exact (congrArg f (cast_sign S hk hn s x y e)).trans
    (map_zsmul f (s.sign : ℤ) _)

end IndexGeometry.TOP05.KuCubeSigns
