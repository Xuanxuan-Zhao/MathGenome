import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.OddMovieGluing

noncomputable section
open scoped unitInterval Topology
namespace IndexGeometry.TOP08.OddMovieGluing
open MonoSpec OddMovieSpec JointTopology.Homotopy.HObCo.Spec Set Filter

private def first (t : I) : I := projIcc 0 1 zero_le_one (2*t.val)

private lemma middle {a : ℝ} (h : projIcc 0 1 zero_le_one a = half) : a = 1/2 := by
  have e : max 0 (min 1 a) = (1/2 : ℝ) := congrArg Subtype.val h
  rcases le_total 0 (min 1 a) with hl | hl
  · rw [max_eq_right hl] at e
    rcases le_total a 1 with hu | hu
    · rwa [min_eq_right hu] at e
    · rw [min_eq_left hu] at e
      norm_num at e
  · rw [max_eq_left hl] at e
    norm_num at e

private lemma frozen {t : I} (h : t.val ≤ 1/2) : τ t = 0 :=
  projIcc_of_le_left zero_le_one (by linarith : 2*t.val-1 ≤ 0)

variable {k : ℕ} {E B : Type} [TopologicalSpace E] [TopologicalSpace B]

private def marks (z : Space k) : Set (Movie k) := {(quarter,z),(late,z)}
private def joinMap (G H : Movie k → E) (y : Movie k) :=
  if y.1.val ≤ 1/2 then G (first y.1,y.2) else H (τ y.1,y.2)

private lemma secondCont : Continuous (fun y : Movie k => (τ y.1,y.2)) :=
  (continuous_projIcc.comp (by fun_prop : Continuous fun y : Movie k =>
    2*y.1.val-1)).prodMk continuous_snd

private lemma paste {z : Space k} {G H : Movie k → E}
    (cG : ContinuousOn G {(half,z)}ᶜ) (cH : ContinuousOn H {(half,z)}ᶜ)
    (seam : ∀ x, H (0,x) = G (1,x)) :
    ContinuousOn (joinMap G H) (marks z)ᶜ := by
  have left : Continuous (fun y : Movie k => (first y.1,y.2)) :=
    (continuous_projIcc.comp (by fun_prop : Continuous fun y : Movie k =>
      2*y.1.val)).prodMk continuous_snd
  have a : MapsTo (fun y : Movie k => (first y.1,y.2)) (marks z)ᶜ {(half,z)}ᶜ := by
    intro y hy he
    change (first y.1,y.2) = (half,z) at he
    have ht := middle (congrArg Prod.fst he : first y.1 = half)
    apply hy
    exact Or.inl (Prod.ext (Subtype.ext (by change y.1.val = 1/4; linarith)) (by have hs := congrArg Prod.snd he; exact hs))
  have b : MapsTo (fun y : Movie k => (τ y.1,y.2)) (marks z)ᶜ {(half,z)}ᶜ := by
    intro y hy he
    change (τ y.1,y.2) = (half,z) at he
    have ht := middle (congrArg Prod.fst he : τ y.1 = half)
    apply hy
    exact Or.inr (show y = (late,z) from
      Prod.ext (Subtype.ext (by change y.1.val = 3/4; linarith)) (by have hs := congrArg Prod.snd he; exact hs))
  rw [continuousOn_iff_continuous_domRestrict]
  refine Continuous.if_le (cG.comp left.continuousOn a).domRestrict
    (cH.comp secondCont.continuousOn b).domRestrict
    (show Continuous (fun y : ↥((marks z)ᶜ) => y.val.1.val) by fun_prop)
    (continuous_const (y := (1/2 : ℝ))) ?_
  intro y hy
  change y.val.1.val = 1/2 at hy
  have eq : first y.val.1 = 1 :=
    projIcc_of_right_le zero_le_one (by linarith : 1 ≤ 2*y.val.1.val)
  change G (first y.val.1,y.val.2) = H (τ y.val.1,y.val.2)
  rw [eq, frozen hy.le, seam]

private def lift (p : C(E,B)) (f : C(Movie k,B)) (G H : Movie k → E)
    (pg : ∀ y, p (G y) = f (0,y.2)) (ph : ∀ y, p (H y) = f y)
    {S : Set (Movie k)} (hc : ContinuousOn (joinMap G H) S) :
    LiftOn (base f) p S where
  map := ⟨_,hc.domRestrict⟩
  over x := by
    change p (joinMap G H x.val) = f (τ x.val.1,x.val.2)
    unfold joinMap
    split
    next h => rw [pg, frozen h]
    next => exact ph _

omit [TopologicalSpace E] in
private lemma start (G H : Movie k → E) (x : Space k) :
    joinMap G H (0,x) = G (0,x) := by
  have h : first 0 = 0 := projIcc_of_le_left zero_le_one (by norm_num : 2*(0 : I).val ≤ 0)
  simp [joinMap,h]

omit [TopologicalSpace E] in
private lemma finish (G H : Movie k → E) (x : Space k) :
    joinMap G H (1,x) = H (1,x) := by
  have h : τ 1 = 1 := projIcc_of_right_le zero_le_one (by norm_num : 1 ≤ 2*(1 : I).val-1)
  norm_num [joinMap,h]

theorem paired : OddMovieSpec.paired := by
  intro r k E B _ _ p f z G H₀ H₁ cG pg c₀ c₁ p₀ p₁ j₀ j₁ i P g
  have dis : Disjoint P {y | Ends y} := by
    apply Set.disjoint_left.mpr
    intro y hy he
    change y = (quarter,z) ∨ y = (late,z) at hy
    change y.1 = 0 ∨ y.1 = 1 at he
    rcases hy with rfl | rfl <;> norm_num [quarter,late,Subtype.ext_iff] at he
  have sub : {y | Ends y} ⊆ Pᶜ := fun _ he hm => Set.disjoint_left.mp dis hm he
  have a : ContinuousOn (joinMap G H₀) Pᶜ := paste cG c₀.continuousOn j₀
  have b : ContinuousOn (joinMap G H₁) Pᶜ := paste cG c₁ j₁
  refine ⟨(finite_singleton i).insert (quarter,z),dis,
    lift p f G H₀ pg p₀ (a.mono sub), lift p f G H₁ pg p₁ (b.mono sub),
    lift p f G H₀ pg p₀ a, lift p f G H₁ pg p₁ b,
    fun _ _ h => congrArg (joinMap G H₀) h, fun _ _ h => congrArg (joinMap G H₁) h,
    start G H₀, start G H₁, finish G H₀, finish G H₁, ?_, ?_, ?_⟩
  · let U : Set (Movie k) := {y | 1/2 < y.1.val}
    have hu : U ∈ 𝓝 i :=
      (isOpen_lt continuous_const (continuous_subtype_val.comp continuous_fst)).mem_nhds
        (by change (1:ℝ)/2 < 3/4; norm_num)
    have hc : ContinuousOn (joinMap G H₀) U := by
      apply (c₀.comp (secondCont (k := k))).continuousOn.congr
      intro y hy
      exact ite_eq_right (not_le.mpr (show 1/2 < y.1.val from hy))
    exact ⟨U,hu,lift p f G H₀ pg p₀ hc, fun _ _ h => congrArg (joinMap G H₀) h⟩
  · intro x hx
    have hx' : x.val = (quarter,z) := Or.resolve_right
      (show x.val = (quarter,z) ∨ x.val = i from x.property) hx
    have h : ∀ᶠ y in 𝓝 x.val, y.1.val < 1/2 :=
      (isOpen_lt (continuous_subtype_val.comp continuous_fst) continuous_const).mem_nhds
        (by rw [hx']; change (1:ℝ)/4 < 1/2; norm_num)
    filter_upwards [h] with y hy _
    change joinMap G H₀ y = joinMap G H₁ y
    simp only [joinMap, ite_eq_left hy.le]
  · have h : ∀ᶠ y in 𝓝 i, 1/2 < y.1.val :=
      (isOpen_lt continuous_const (continuous_subtype_val.comp continuous_fst)).mem_nhds
        (by change (1:ℝ)/2 < 3/4; norm_num)
    filter_upwards [h] with y hy _
    change joinMap G H₁ y = _
    exact ite_eq_right (not_le.mpr hy)

end IndexGeometry.TOP08.OddMovieGluing
