import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.SegreClosedImmersion
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.RepresentableProjectivePoints
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.FiberProductRestrictions
import Batteries.Tactic.OpenPrivate

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial
open scoped AlgebraicGeometry

universe u

namespace SchemeFoundations.SegreClosedImmersion

open Specs.SchemeFoundations.SegreClosedImmersion
open Specs.SchemeFoundations.RelativeProjectiveSpace
open Specs.SchemeFoundations.RepresentableProjectivePoints
open Specs.SchemeFoundations.ProjTwistingLine (restrictModule)
open SchemeFoundations.LineBundleSpecs

open private pullTuple chartCoordinates_pullback generates_of_cover coefficient_injective
  chart_hom_ext chartIso chartIso_over chartIso_coord from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.RepresentableProjectivePoints
open private tensorSection_smul from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.LineBundles
open private restrictModule_comp restrictModule_smul restrict_appLE
  from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ProjTwistingLine

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable {m n : ℕ} (p : Row m × Col n)
variable (A : Type u) [CommRing A]

private theorem chartHom_z (q : Row m × Col n) :
    chartHom p A (z p A q) = x p A q.1 * y p A q.2 := by
  unfold z
  split
  next h =>
    have eq := (index m n).injective h
    subst q
    simp [x, y]
  next h => simp [chartHom]

private def chartSection : MvPolynomial (ProductIndex.{u} p) A →ₐ[A]
    MvPolynomial (ChartIndex.{u} p) A :=
  aeval (Sum.elim (fun i => z p A (i.down.val, p.2)) (fun j => z p A (p.1, j.down.val)))

private theorem chartSection_x (i : Row m) :
    chartSection p A (x p A i) = z p A (i, p.2) := by
  unfold x
  split
  next h => subst i; simp [z]
  next h => simp [chartSection]

private theorem chartSection_y (j : Col n) :
    chartSection p A (y p A j) = z p A (p.1, j) := by
  unfold y
  split
  next h => subst j; simp [z]
  next h => simp [chartSection]

private theorem chartHom_surjective : Function.Surjective (chartHom p A) := by
  have eq : (chartHom p A).comp (chartSection p A) = AlgHom.id A _ := by
    ext k
    rcases k with i | j
    · rcases i with ⟨i, hi⟩
      simp [chartSection, chartHom_z, x, y, hi]
    · rcases j with ⟨j, hj⟩
      simp [chartSection, chartHom_z, x, y, hj]
  exact fun a => ⟨chartSection p A a, congrArg (fun f : _ →ₐ[A] _ => f a) eq⟩

private theorem pivot_le_minors : pivotIdeal p A ≤ minorsIdeal p A := by
  apply Ideal.span_le.mpr
  rintro _ ⟨q, rfl⟩
  have h : z p A q * z p A p - z p A (q.1, p.2) * z p A (p.1, q.2) ∈
      minorsIdeal p A := by
    apply Ideal.subset_span
    exact ⟨(q, p), rfl⟩
  rw [show z p A p = 1 by simp [z], mul_one] at h
  exact h

private theorem minors_le_kernel : minorsIdeal p A ≤ RingHom.ker (chartHom p A).toRingHom := by
  apply Ideal.span_le.mpr
  rintro _ ⟨⟨q, r⟩, rfl⟩
  change chartHom p A (_ - _) = 0
  rw [map_sub, map_mul, map_mul, chartHom_z, chartHom_z, chartHom_z, chartHom_z]
  ring

private theorem kernel_le_pivot : RingHom.ker (chartHom p A).toRingHom ≤ pivotIdeal p A := by
  let I := pivotIdeal p A
  have eq : ((Ideal.Quotient.mkₐ A I).comp (chartSection p A)).comp (chartHom p A) =
      Ideal.Quotient.mkₐ A I := by
    ext k
    let q := (index m n).symm k.down.val
    have hz : z p A q = X k := by
      have hq : index m n q = k.down.val := (index m n).apply_symm_apply _
      simp only [z, hq, dite_eq_right k.down.property]
    rw [← hz]
    change Ideal.Quotient.mk I (chartSection p A (chartHom p A (z p A q))) =
      Ideal.Quotient.mk I (z p A q)
    rw [chartHom_z, map_mul, chartSection_x, chartSection_y, eq_comm, ← sub_eq_zero, ← map_sub]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_range_self q))
  intro r hr
  change chartHom p A r = 0 at hr
  have he := congrArg (fun f : _ →ₐ[A] _ => f r) eq
  change Ideal.Quotient.mk I (chartSection p A (chartHom p A r)) = Ideal.Quotient.mk I r at he
  rw [hr, map_zero, map_zero] at he
  exact Ideal.Quotient.eq_zero_iff_mem.mp he.symm

theorem chartAlgebra : ChartAlgebraStatement.{u} := by
  intro m n p A _
  have h₁ := pivot_le_minors p A
  have h₂ := minors_le_kernel p A
  have h₃ := kernel_le_pivot p A
  exact ⟨chartHom_z p A, chartHom_surjective p A, le_antisymm h₃ (h₁.trans h₂),
    le_antisymm h₁ (h₂.trans h₃)⟩

variable {S : Scheme.{u}}

private abbrev overPr₁ (S : Scheme.{u}) (m n : ℕ) : product S m n ⟶ projectiveSpace S m :=
  Over.homMk (pr₁ S m n) rfl

private abbrev overPr₂ (S : Scheme.{u}) (m n : ℕ) : product S m n ⟶ projectiveSpace S n :=
  Over.homMk (pr₂ S m n) pullback.condition.symm

private theorem coordinate_on_smaller {r : ℕ} {T : Over S} {F : StandardCharts S r}
    {q : Tuple T.left r} {f : T ⟶ projectiveSpace S r}
    (hc : HasChartCoordinates F q f) (i j : Fin (r + 1))
    {W : T.left.Opens} (hW : W ≤ f.left ⁻¹ᵁ F.opens i) :
    restrictModule (V := W) le_top (q.sectionAt j) =
      f.left.appLE _ W hW (F.coord i j) • restrictModule (V := W) le_top (q.sectionAt i) := by
  obtain ⟨h, e⟩ := hc i
  have h' : W ≤ nonvanishing (q.sectionAt i) := h.symm ▸ hW
  have eq := congrArg (restrictModule h') (e j)
  rw [restrictModule_smul, restrictModule_comp, restrictModule_comp, restrict_appLE] at eq
  exact eq

theorem construction : ConstructionStatement.{u} := by
  intro S m n C D E
  obtain ⟨a, ha, hac⟩ := RepresentableProjectivePoints.universalTuple S m C
  obtain ⟨b, hb, hbc⟩ := RepresentableProjectivePoints.universalTuple S n D
  let a' := pullTuple (pr₁ S m n) a
  let b' := pullTuple (pr₂ S m n) b
  have hac' : HasChartCoordinates C a' (overPr₁ S m n) := by
    have eq := chartCoordinates_pullback a (𝟙 _) hac (overPr₁ S m n)
    rw [Category.comp_id] at eq
    exact eq
  have hbc' : HasChartCoordinates D b' (overPr₂ S m n) := by
    have eq := chartCoordinates_pullback b (𝟙 _) hbc (overPr₂ S m n)
    rw [Category.comp_id] at eq
    exact eq
  let L : LineBundle (product S m n).left :=
    ⟨tensor a'.line.val b'.line.val,
      LineBundles.tensorIsLineBundle _ _ _ a'.line.property b'.line.property⟩
  let s (k : Fin (dimension m n + 1)) : Γ(L.val, ⊤) :=
    let q := (index m n).symm k
    tensorSection a'.line.val b'.line.val ⊤ (a'.sectionAt q.1) (b'.sectionAt q.2)
  have hnv (p : Row m × Col n) : nonvanishing (s (index m n p)) = productOpen p C D := by
    simp only [s, Equiv.symm_apply_apply]
    exact (LineBundles.nonvanishing_tensor a'.line.property b'.line.property
      (a'.sectionAt p.1) (b'.sectionAt p.2)).trans
        (congrArg₂ (· ⊓ ·) (hac' p.1).choose (hbc' p.2).choose)
  have hcover : (⨆ k, nonvanishing (s k)) = ⊤ := by
    apply top_unique
    intro w _
    have haTop := (pr₁ S m n).iSup_preimage_eq_top C.cover
    have hbTop := (pr₂ S m n).iSup_preimage_eq_top D.cover
    obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.mp (haTop.symm ▸
      (show w ∈ (⊤ : (product S m n).left.Opens) from trivial))
    obtain ⟨j, hj⟩ := TopologicalSpace.Opens.mem_iSup.mp (hbTop.symm ▸
      (show w ∈ (⊤ : (product S m n).left.Opens) from trivial))
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨index m n (i, j), (hnv (i, j)).symm ▸ ⟨hi, hj⟩⟩
  let c : Tuple (product S m n).left (dimension m n) :=
    ⟨L, s, generates_of_cover L s hcover⟩
  obtain ⟨f, hf, _⟩ := RepresentableProjectivePoints.chartMap E (product S m n) c
  refine ⟨a, b, c, f, ha, hb, ⟨Iso.refl _, fun q => ?_⟩, hf, ?_⟩
  · change tensorSection _ _ ⊤ _ _ = s (index m n q)
    simp only [s, Equiv.symm_apply_apply]
    rfl
  · intro p
    have hnv' : nonvanishing (c.sectionAt (index m n p)) = productOpen p C D := hnv p
    obtain ⟨h, hc⟩ := hf (index m n p)
    refine ⟨hnv'.symm.trans h, fun q => ?_⟩
    let W := productOpen p C D
    have hw : W ≤ nonvanishing (c.sectionAt (index m n p)) := hnv'.ge
    apply coefficient_injective c (index m n p) hw
    have eqAt (V : (product S m n).left.Opens)
        (e : V = nonvanishing (c.sectionAt (index m n p))) :
        restrictModule (V := V) le_top (c.sectionAt (index m n q)) =
          f.left.appLE _ V (e.trans h).le (E.coord (index m n p) (index m n q)) •
            restrictModule (V := V) le_top (c.sectionAt (index m n p)) := by
      subst V
      exact hc _
    refine (eqAt W hnv'.symm).symm.trans ?_
    have e₁ := coordinate_on_smaller hac' p.1 q.1 (W := W) inf_le_left
    have e₂ := coordinate_on_smaller hbc' p.2 q.2 (W := W) inf_le_right
    change restrictModule (V := W) le_top (s (index m n q)) =
      _ • restrictModule (V := W) le_top (s (index m n p))
    simp only [s, Equiv.symm_apply_apply]
    have htensor (v : Γ(a'.line.val, ⊤)) (w : Γ(b'.line.val, ⊤)) :
        restrictModule (V := W) le_top (tensorSection _ _ ⊤ v w) =
          tensorSection _ _ W (restrictModule le_top v) (restrictModule le_top w) :=
      LineBundles.restrictSection_tensorSection (homOfLE le_top) v w
    rw [htensor (a'.sectionAt q.1) (b'.sectionAt q.2),
      htensor (a'.sectionAt p.1) (b'.sectionAt p.2), e₁, e₂]
    exact tensorSection_smul W _ _ _ _

private theorem appLE_comp_apply {X Y Z : Scheme.{u}} (a : X ⟶ Y) (b : Y ⟶ Z)
    {U : Z.Opens} {V : Y.Opens} {W : X.Opens}
    (hb : V ≤ b ⁻¹ᵁ U) (ha : W ≤ a ⁻¹ᵁ V) (r : Γ(Z, U)) :
    (a ≫ b).appLE U W (by exact ha.trans (a.preimage_mono hb)) r =
      a.appLE V W ha (b.appLE U V hb r) :=
  congrArg (fun t : Γ(Z, U) ⟶ Γ(X, W) => t r)
    (Scheme.Hom.appLE_comp_appLE a b U V W hb ha).symm

private theorem productOpen_cover (C : StandardCharts S m) (D : StandardCharts S n) :
    (⨆ p : Row m × Col n, productOpen p C D) = ⊤ := by
  apply top_unique
  intro w _
  obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.mp
    ((pr₁ S m n).iSup_preimage_eq_top C.cover |>.symm ▸
      (show w ∈ (⊤ : (product S m n).left.Opens) from trivial))
  obtain ⟨j, hj⟩ := TopologicalSpace.Opens.mem_iSup.mp
    ((pr₂ S m n).iSup_preimage_eq_top D.cover |>.symm ▸
      (show w ∈ (⊤ : (product S m n).left.Opens) from trivial))
  exact TopologicalSpace.Opens.mem_iSup.mpr ⟨(i, j), hi, hj⟩

private theorem pullback_product {A B A' B' T S : Scheme.{u}}
    {a : A ⟶ S} {b : B ⟶ S} {a' : A' ⟶ T} {b' : B' ⟶ T} {k : T ⟶ S}
    {g₁ : A' ⟶ A} {g₂ : B' ⟶ B}
    (h₁ : IsPullback g₁ a' a k) (h₂ : IsPullback g₂ b' b k)
    (g : pullback a' b' ⟶ pullback a b)
    (hfst : g ≫ pullback.fst a b = pullback.fst a' b' ≫ g₁)
    (hsnd : g ≫ pullback.snd a b = pullback.snd a' b' ≫ g₂) :
    IsPullback g (pullback.fst a' b' ≫ a') (pullback.fst a b ≫ a) k := by
  have w : g ≫ (pullback.fst a b ≫ a) = (pullback.fst a' b' ≫ a') ≫ k := by
    rw [← Category.assoc, hfst, Category.assoc, h₁.w, Category.assoc]
  apply IsPullback.of_isLimit' ⟨w⟩
  let fst (c : PullbackCone (pullback.fst a b ≫ a) k) :=
    h₁.lift (c.fst ≫ pullback.fst a b) c.snd (by simpa only [Category.assoc] using c.condition)
  let snd (c : PullbackCone (pullback.fst a b ≫ a) k) :=
    h₂.lift (c.fst ≫ pullback.snd a b) c.snd (by simpa only [Category.assoc, ← pullback.condition] using c.condition)
  have h (c) : fst c ≫ a' = snd c ≫ b' := by simp [fst, snd]
  refine PullbackCone.IsLimit.mk _ (fun c => pullback.lift (fst c) (snd c) (h c)) ?_ ?_ ?_
  · intro c
    apply pullback.hom_ext
    · simp only [Category.assoc, hfst, pullback.lift_fst_assoc]
      simp [fst]
    · simp only [Category.assoc, hsnd, pullback.lift_snd_assoc]
      simp [snd]
  · intro c
    simp [fst]
  · intro c r hrg hrt
    apply pullback.hom_ext
    · simp only [pullback.lift_fst]
      apply h₁.hom_ext
      · rw [IsPullback.lift_fst, Category.assoc, ← hfst, ← Category.assoc]
        exact congrArg (· ≫ pullback.fst a b) hrg
      · simpa [fst, Category.assoc] using hrt
    · simp only [pullback.lift_snd]
      apply h₂.hom_ext
      · rw [IsPullback.lift_fst, Category.assoc, ← hsnd, ← Category.assoc]
        exact congrArg (· ≫ pullback.snd a b) hrg
      · simpa [snd, Category.assoc, ← pullback.condition] using hrt

private theorem segre_comparison {T : Scheme.{u}} {k : T ⟶ S}
    {C : StandardCharts S m} {D : StandardCharts S n} {E : StandardCharts S (dimension m n)}
    {C' : StandardCharts T m} {D' : StandardCharts T n} {E' : StandardCharts T (dimension m n)}
    {f : product S m n ⟶ projectiveSpace S (dimension m n)}
    {f' : product T m n ⟶ projectiveSpace T (dimension m n)}
    (hf : HasSegreCharts C D E f) (hf' : HasSegreCharts C' D' E' f')
    {g₁ : (projectiveSpace T m).left ⟶ (projectiveSpace S m).left}
    {g₂ : (projectiveSpace T n).left ⟶ (projectiveSpace S n).left}
    {g₃ : (projectiveSpace T (dimension m n)).left ⟶ (projectiveSpace S (dimension m n)).left}
    (h₁ : IsChartComparison k C C' g₁) (h₂ : IsChartComparison k D D' g₂)
    (h₃ : IsChartComparison k E E' g₃)
    (g : (product T m n).left ⟶ (product S m n).left)
    (hfst : g ≫ pr₁ S m n = pr₁ T m n ≫ g₁)
    (hsnd : g ≫ pr₂ S m n = pr₂ T m n ≫ g₂) :
    IsPullback g f'.left f.left g₃ := by
  have hp : IsPullback g (product T m n).hom (product S m n).hom k :=
    pullback_product h₁.1 h₂.1 g hfst hsnd
  have heq : g ≫ f.left = f'.left ≫ g₃ := by
    refine ((product T m n).left.openCoverOfIsOpenCover (fun p => productOpen p C' D')
      (productOpen_cover C' D')).hom_ext _ _ (fun p => ?_)
    change Row m × Col n at p
    let W := productOpen p C' D'
    let V := productOpen p C D
    let i := index m n p
    obtain ⟨hfOpen, hfc⟩ := hf p
    obtain ⟨hfOpen', hfc'⟩ := hf' p
    obtain ⟨h₁Open, h₁c⟩ := h₁.2 p.1
    obtain ⟨h₂Open, h₂c⟩ := h₂.2 p.2
    obtain ⟨h₃Open, h₃c⟩ := h₃.2 i
    have hW : W = g ⁻¹ᵁ V := by
      simp only [W, V, productOpen, ← Scheme.Hom.comp_preimage, ← hfst, ← hsnd, h₁Open, h₂Open]
      rfl
    have hL : W ≤ (g ≫ f.left) ⁻¹ᵁ E.opens i := by
      rw [Scheme.Hom.comp_preimage, ← hfOpen, ← hW]
    have hR : W ≤ (f'.left ≫ g₃) ⁻¹ᵁ E.opens i := by
      rw [Scheme.Hom.comp_preimage, ← h₃Open, ← hfOpen']
    change W.ι ≫ (g ≫ f.left) = W.ι ≫ (f'.left ≫ g₃)
    have htL : ⊤ ≤ W.ι ⁻¹ᵁ ((g ≫ f.left) ⁻¹ᵁ E.opens i) := by
      rw [← W.ι_preimage_self]
      exact W.ι.preimage_mono hL
    have htR : ⊤ ≤ W.ι ⁻¹ᵁ ((f'.left ≫ g₃) ⁻¹ᵁ E.opens i) := by
      rw [← W.ι_preimage_self]
      exact W.ι.preimage_mono hR
    apply chart_hom_ext E i htL htR
    · have hbase : (g ≫ f.left) ≫ (projectiveSpace S (dimension m n)).hom =
          (f'.left ≫ g₃) ≫ (projectiveSpace S (dimension m n)).hom := by
        rw [Category.assoc, Over.w, Category.assoc, h₃.1.w, ← Category.assoc, Over.w, hp.w]
      simp only [Category.assoc] at hbase ⊢
      rw [hbase]
    · intro j
      let q := (index m n).symm j
      have hj : index m n q = j := (index m n).apply_symm_apply j
      have hcoord : (g ≫ f.left).appLE _ W hL (E.coord i (index m n q)) =
          (f'.left ≫ g₃).appLE _ W hR (E.coord i (index m n q)) := by
        rw [appLE_comp_apply g f.left hfOpen.le hW.le, hfc, map_mul,
          appLE_comp_apply f'.left g₃ h₃Open.le hfOpen'.le, h₃c, hfc']
        rw [← appLE_comp_apply g (pr₁ S m n) (V := productOpen p C D)
          inf_le_left hW.le,
          ← appLE_comp_apply g (pr₂ S m n) (V := productOpen p C D) inf_le_right hW.le]
        simp only [hfst, hsnd]
        rw [appLE_comp_apply (pr₁ T m n) g₁ (W := W) h₁Open.le inf_le_left,
          appLE_comp_apply (pr₂ T m n) g₂ (W := W) h₂Open.le inf_le_right, h₁c, h₂c]
      rw [← hj]
      rw [appLE_comp_apply W.ι (g ≫ f.left) hL W.ι_preimage_self.ge,
        appLE_comp_apply W.ι (f'.left ≫ g₃) hR W.ι_preimage_self.ge, hcoord]
  have hbig : IsPullback g (f'.left ≫ (projectiveSpace T (dimension m n)).hom)
      (f.left ≫ (projectiveSpace S (dimension m n)).hom) k := by
    simpa only [Over.w] using hp
  exact hbig.of_bot heq h₃.1

theorem baseChange : Specs.SchemeFoundations.SegreClosedImmersion.BaseChangeStatement.{u} := by
  intro S T k m n C D E C' D' E' f f' hf hf'
  obtain ⟨_, g₁, _, _, _, _, h₁, h₁c⟩ := RelativeProjectiveSpace.baseChange k m C C'
  obtain ⟨_, g₂, _, _, _, _, h₂, h₂c⟩ := RelativeProjectiveSpace.baseChange k n D D'
  obtain ⟨_, g₃, _, _, _, _, h₃, h₃c⟩ := RelativeProjectiveSpace.baseChange k (dimension m n) E E'
  let g : (product T m n).left ⟶ (product S m n).left :=
    pullback.map _ _ _ _ g₁ g₂ k h₁.w.symm h₂.w.symm
  have hfst : g ≫ pr₁ S m n = pr₁ T m n ≫ g₁ := by simp [g]
  have hsnd : g ≫ pr₂ S m n = pr₂ T m n ≫ g₂ := by simp [g]
  exact ⟨g₁, g₂, g₃, g, ⟨h₁, h₁c⟩, ⟨h₂, h₂c⟩, ⟨h₃, h₃c⟩, hfst, hsnd,
    segre_comparison hf hf' ⟨h₁, h₁c⟩ ⟨h₂, h₂c⟩ ⟨h₃, h₃c⟩ g hfst hsnd⟩

private theorem sumSpace_pullback (I J : Type u) (S : Scheme.{u}) :
    IsPullback (AffineSpace.reindex Sum.inl S) (AffineSpace.reindex Sum.inr S)
      (AffineSpace I S ↘ S) (AffineSpace J S ↘ S) := by
  apply IsPullback.of_isLimit' ⟨by simp [AffineSpace.reindex_over]⟩
  let xy (c : PullbackCone (AffineSpace I S ↘ S) (AffineSpace J S ↘ S)) :
      I ⊕ J → Γ(c.pt, ⊤) :=
    Sum.elim (fun i => c.fst.appTop (AffineSpace.coord S i))
      (fun j => c.snd.appTop (AffineSpace.coord S j))
  refine PullbackCone.IsLimit.mk _
    (fun c => AffineSpace.homOfVector (c.fst ≫ (AffineSpace I S ↘ S)) (xy c)) ?_ ?_ ?_
  · intro c
    apply AffineSpace.hom_ext
    · simp [AffineSpace.reindex_over, AffineSpace.homOfVector_over]
    · intro i
      simp [AffineSpace.reindex_appTop_coord, AffineSpace.homOfVector_appTop_coord, xy]
  · intro c
    apply AffineSpace.hom_ext
    · simpa [AffineSpace.reindex_over, AffineSpace.homOfVector_over] using c.condition
    · intro j
      simp [AffineSpace.reindex_appTop_coord, AffineSpace.homOfVector_appTop_coord, xy]
  · intro c a ha hb
    apply AffineSpace.hom_ext
    · rw [AffineSpace.homOfVector_over, ← ha]
      simp [AffineSpace.reindex_over]
    · rintro (i | j)
      · change a ≫ AffineSpace.reindex Sum.inl S = c.fst at ha
        rw [AffineSpace.homOfVector_appTop_coord]
        have t := congrArg (fun f => Scheme.Hom.appTop f (AffineSpace.coord S i)) ha
        simpa [AffineSpace.reindex_appTop_coord, xy] using t
      · change a ≫ AffineSpace.reindex Sum.inr S = c.snd at hb
        rw [AffineSpace.homOfVector_appTop_coord]
        have t := congrArg (fun f => Scheme.Hom.appTop f (AffineSpace.coord S j)) hb
        simpa [AffineSpace.reindex_appTop_coord, xy] using t

private theorem productChartIso (C : StandardCharts S m) (D : StandardCharts S n) :
    ∃ d : (productOpen p C D).toScheme ≅ AffineSpace (ProductIndex.{u} p) S,
      d.hom ≫ AffineSpace (ProductIndex.{u} p) S ↘ S = (productOpen p C D).ι ≫ (product S m n).hom ∧
      (∀ i : CoordinateIndices p.1, d.hom.appTop (AffineSpace.coord S (Sum.inl (ULift.up i))) =
        (productOpen p C D).topIso.inv ((pr₁ S m n).appLE _ _ inf_le_left (C.coord p.1 i))) ∧
      (∀ j : CoordinateIndices p.2, d.hom.appTop (AffineSpace.coord S (Sum.inr (ULift.up j))) =
        (productOpen p C D).topIso.inv ((pr₂ S m n).appLE _ _ inf_le_right (D.coord p.2 j))) := by
  let W := productOpen p C D
  let U := C.opens p.1
  let V := D.opens p.2
  let r₁ := (pr₁ S m n).resLE U W inf_le_left
  let r₂ := (pr₂ S m n).resLE V W inf_le_right
  let a := U.ι ≫ (projectiveSpace S m).hom
  let b := V.ι ≫ (projectiveSpace S n).hom
  obtain ⟨e, ⟨e₁, e₂⟩, _⟩ := FiberProductRestrictions.open_fiber_product
    (projectiveSpace S m).hom (projectiveSpace S n).hom U V
  have qe₁ : e.hom ≫ pullback.fst a b = r₁ := by
    apply (cancel_mono U.ι).mp
    rw [Scheme.Hom.resLE_comp_ι, Category.assoc]
    exact e₁
  have qe₂ : e.hom ≫ pullback.snd a b = r₂ := by
    apply (cancel_mono V.ι).mp
    rw [Scheme.Hom.resLE_comp_ι, Category.assoc]
    exact e₂
  let e₁' := chartIso C p.1
  let e₂' := chartIso D p.2
  have ha : a ≫ 𝟙 S = e₁'.hom ≫ AffineSpace (ULift.{u} (CoordinateIndices p.1)) S ↘ S := by
    rw [Category.comp_id]; exact (chartIso_over C p.1).symm
  have hb : b ≫ 𝟙 S = e₂'.hom ≫ AffineSpace (ULift.{u} (CoordinateIndices p.2)) S ↘ S := by
    rw [Category.comp_id]; exact (chartIso_over D p.2).symm
  let t := asIso (pullback.map a b _ _ e₁'.hom e₂'.hom (𝟙 S) ha hb)
  let h := sumSpace_pullback (ULift.{u} (CoordinateIndices p.1)) (ULift.{u} (CoordinateIndices p.2)) S
  let d := e ≪≫ t ≪≫ h.isoPullback.symm
  have d₁ : d.hom ≫ AffineSpace.reindex Sum.inl S = r₁ ≫ e₁'.hom := by
    simp only [d, t, Iso.trans_hom, Iso.symm_hom, asIso_hom, Category.assoc]
    rw [h.isoPullback_inv_fst, pullback.lift_fst, ← Category.assoc, qe₁]
  have d₂ : d.hom ≫ AffineSpace.reindex Sum.inr S = r₂ ≫ e₂'.hom := by
    simp only [d, t, Iso.trans_hom, Iso.symm_hom, asIso_hom, Category.assoc]
    rw [h.isoPullback_inv_snd, pullback.lift_snd, ← Category.assoc, qe₂]
  refine ⟨d, ?_, ?_, ?_⟩
  · rw [← AffineSpace.reindex_over (i := Sum.inl) S, ← Category.assoc, d₁, Category.assoc,
      chartIso_over, Scheme.Hom.resLE_comp_ι_assoc]
    rfl
  · intro i
    have eq := congrArg (fun f => Scheme.Hom.appTop f (AffineSpace.coord S (ULift.up i))) d₁
    simp only [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, AffineSpace.reindex_appTop_coord] at eq
    change d.hom.appTop (AffineSpace.coord S (Sum.inl (ULift.up i))) = _
    refine eq.trans ?_
    rw [show e₁'.hom.appTop (AffineSpace.coord S (ULift.up i)) = _ from chartIso_coord C p.1 i]
    simp only [r₁, Scheme.Hom.appTop, Scheme.Hom.resLE_app_top, CommRingCat.comp_apply]
    change W.topIso.inv ((pr₁ S m n).appLE U W inf_le_left
        (U.topIso.hom (U.topIso.inv (C.coord p.1 i)))) = _
    rw [CommRingCat.hom_inv_apply]
    rfl
  · intro j
    have eq := congrArg (fun f => Scheme.Hom.appTop f (AffineSpace.coord S (ULift.up j))) d₂
    simp only [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, AffineSpace.reindex_appTop_coord] at eq
    change d.hom.appTop (AffineSpace.coord S (Sum.inr (ULift.up j))) = _
    refine eq.trans ?_
    rw [show e₂'.hom.appTop (AffineSpace.coord S (ULift.up j)) = _ from chartIso_coord D p.2 j]
    simp only [r₂, Scheme.Hom.appTop, Scheme.Hom.resLE_app_top, CommRingCat.comp_apply]
    change W.topIso.inv ((pr₂ S m n).appLE V W inf_le_right
        (V.topIso.hom (V.topIso.inv (D.coord p.2 j)))) = _
    rw [CommRingCat.hom_inv_apply]
    rfl

private theorem specMap_appTop {A B : CommRingCat.{u}} (f : A ⟶ B) (x : A) :
    (Spec.map f).appTop ((Scheme.ΓSpecIso A).inv x) = (Scheme.ΓSpecIso B).inv (f x) :=
  congrArg (fun a : A ⟶ Γ(Spec B, ⊤) => a x) (Scheme.ΓSpecIso_inv_naturality f).symm

private theorem specMap_surj_closed {A B : CommRingCat.{u}} {W V : Scheme.{u}}
    (r : W ⟶ V) (e : V ≅ Spec A) (d : W ≅ Spec B) (g : A ⟶ B)
    (hr : r ≫ e.hom = d.hom ≫ Spec.map g) (hg : Function.Surjective g) :
    IsClosedImmersion r := by
  exact (MorphismProperty.arrow_mk_iso_iff @IsClosedImmersion (Arrow.isoMk d e hr.symm)).mpr
    (IsClosedImmersion.spec_of_surjective g hg)

private theorem affine_chart_models (A : CommRingCat.{u})
    {C : StandardCharts (Spec A) m} {D : StandardCharts (Spec A) n}
    {E : StandardCharts (Spec A) (dimension m n)}
    {f : product (Spec A) m n ⟶ projectiveSpace (Spec A) (dimension m n)}
    (hf : HasSegreCharts C D E f) (p : Row m × Col n) :
    ∃ (h : productOpen p C D = f.left ⁻¹ᵁ E.opens (index m n p))
      (e : (E.opens (index m n p)).toScheme ≅ Spec (.of (MvPolynomial (ChartIndex.{u} p) A)))
      (d : (productOpen p C D).toScheme ≅ Spec (.of (MvPolynomial (ProductIndex.{u} p) A))),
      f.left.resLE _ _ h.le ≫ e.hom = d.hom ≫ Spec.map (CommRingCat.ofHom (chartHom p A).toRingHom) ∧
      (∀ q, e.inv.appTop ((E.opens (index m n p)).topIso.inv
          (E.coord (index m n p) (index m n q))) = (Scheme.ΓSpecIso _).inv (z p A q)) ∧
      (∀ i, d.inv.appTop ((productOpen p C D).topIso.inv
          ((pr₁ (Spec A) m n).appLE _ _ inf_le_left (C.coord p.1 i))) =
        (Scheme.ΓSpecIso _).inv (x p A i)) ∧
      (∀ j, d.inv.appTop ((productOpen p C D).topIso.inv
          ((pr₂ (Spec A) m n).appLE _ _ inf_le_right (D.coord p.2 j))) =
        (Scheme.ΓSpecIso _).inv (y p A j)) := by
  let i₀ := index m n p
  let U := E.opens i₀
  let W := productOpen p C D
  let e₀ := chartIso E i₀
  obtain ⟨d₀, hd₀, hx₀, hy₀⟩ := productChartIso p C D
  let e := e₀ ≪≫ AffineSpace.SpecIso (ChartIndex.{u} p) A
  let d := d₀ ≪≫ AffineSpace.SpecIso (ProductIndex.{u} p) A
  obtain ⟨h, hfcoord⟩ := hf p
  let r := f.left.resLE U W h.le
  let g := CommRingCat.ofHom (chartHom p A).toRingHom
  have hz (q : Row m × Col n) : e.inv.appTop (U.topIso.inv (E.coord i₀ (index m n q))) =
      (Scheme.ΓSpecIso _).inv (z p A q) := by
    by_cases hq : index m n q = i₀
    · rw [hq, E.self, map_one, map_one, z, dite_eq_left hq, map_one]
    · rw [← chartIso_coord E i₀ ⟨index m n q, hq⟩]
      change ((AffineSpace.SpecIso _ A).inv ≫ e₀.inv).appTop
        (e₀.hom.appTop (AffineSpace.coord _ _)) = _
      rw [← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop]
      rw [Category.assoc, e₀.inv_hom_id, Category.comp_id, AffineSpace.SpecIso_inv_appTop_coord]
      change index m n q ≠ index m n p at hq
      simp only [z, dite_eq_right hq]
      rfl
  have hx (i : Row m) : d.inv.appTop (W.topIso.inv
      ((pr₁ (Spec A) m n).appLE _ _ inf_le_left (C.coord p.1 i))) =
      (Scheme.ΓSpecIso _).inv (x p A i) := by
    by_cases hi : i = p.1
    · subst i
      rw [x, dite_eq_left rfl, C.self, map_one, map_one, map_one, map_one]
    · rw [← hx₀ ⟨i, hi⟩]
      change ((AffineSpace.SpecIso _ A).inv ≫ d₀.inv).appTop
        (d₀.hom.appTop (AffineSpace.coord _ _)) = _
      rw [← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop]
      rw [Category.assoc, d₀.inv_hom_id, Category.comp_id, AffineSpace.SpecIso_inv_appTop_coord]
      simp only [x, dite_eq_right hi]
  have hy (j : Col n) : d.inv.appTop (W.topIso.inv
      ((pr₂ (Spec A) m n).appLE _ _ inf_le_right (D.coord p.2 j))) =
      (Scheme.ΓSpecIso _).inv (y p A j) := by
    by_cases hj : j = p.2
    · subst j
      rw [y, dite_eq_left rfl, D.self, map_one, map_one, map_one, map_one]
    · rw [← hy₀ ⟨j, hj⟩]
      change ((AffineSpace.SpecIso _ A).inv ≫ d₀.inv).appTop
        (d₀.hom.appTop (AffineSpace.coord _ _)) = _
      rw [← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop]
      rw [Category.assoc, d₀.inv_hom_id, Category.comp_id, AffineSpace.SpecIso_inv_appTop_coord]
      simp only [y, dite_eq_right hj]
  refine ⟨h, e, d, ?_, hz, hx, hy⟩
  have heBase : e.inv ≫ U.ι ≫ (projectiveSpace (Spec A) (dimension m n)).hom =
      Spec.map (CommRingCat.ofHom (MvPolynomial.C : A →+*
        MvPolynomial (ChartIndex.{u} p) A)) := by
    change (AffineSpace.SpecIso _ A).inv ≫ e₀.inv ≫ U.ι ≫
      (projectiveSpace (Spec A) (dimension m n)).hom = _
    have eqOver := chartIso_over E i₀
    change e₀.hom ≫ _ = U.ι ≫ _ at eqOver
    rw [← eqOver, e₀.inv_hom_id_assoc, AffineSpace.SpecIso_inv_over]
  have hdBase : d.inv ≫ W.ι ≫ (product (Spec A) m n).hom =
      Spec.map (CommRingCat.ofHom (MvPolynomial.C : A →+* MvPolynomial (ProductIndex.{u} p) A)) := by
    change (AffineSpace.SpecIso _ A).inv ≫ d₀.inv ≫ W.ι ≫ (product (Spec A) m n).hom = _
    rw [show W.ι ≫ (product (Spec A) m n).hom = _ from hd₀.symm, d₀.inv_hom_id_assoc,
      AffineSpace.SpecIso_inv_over]
  have hbaseR : r ≫ U.ι ≫ (projectiveSpace (Spec A) (dimension m n)).hom =
      W.ι ≫ (product (Spec A) m n).hom := by
    rw [Scheme.Hom.resLE_comp_ι_assoc, Over.w]
  have hbaseE : e.hom ≫ Spec.map (CommRingCat.ofHom (MvPolynomial.C :
      A →+* MvPolynomial (ChartIndex.{u} p) A)) = U.ι ≫ (projectiveSpace (Spec A) (dimension m n)).hom := by
    rw [← heBase, Iso.hom_inv_id_assoc]
  have heq : d.inv ≫ r ≫ e.hom = Spec.map g := by
    apply ext_of_isAffine
    apply (cancel_epi (Scheme.ΓSpecIso _).inv).mp
    apply CommRingCat.hom_ext
    apply MvPolynomial.ringHom_ext
    · intro c
      let fc := CommRingCat.ofHom (MvPolynomial.C : A →+* MvPolynomial (ChartIndex.{u} p) A)
      have eq : (d.inv ≫ r ≫ e.hom) ≫ Spec.map fc = Spec.map g ≫ Spec.map fc := by
        rw [Category.assoc, Category.assoc, show e.hom ≫ Spec.map fc = _ from hbaseE,
          hbaseR, hdBase, ← Spec.map_comp]
        congr 1
        apply CommRingCat.hom_ext
        apply RingHom.ext
        intro a
        exact (chartHom p A).commutes a |>.symm
      have eq' := congrArg (fun t => t.appTop ((Scheme.ΓSpecIso A).inv c)) eq
      simp only [Scheme.Hom.comp_appTop, CommRingCat.comp_apply] at eq'
      have eC : (Spec.map fc).appTop ((Scheme.ΓSpecIso A).inv c) =
          (Scheme.ΓSpecIso _).inv (MvPolynomial.C c) := specMap_appTop fc c
      rw [eC] at eq'
      exact eq'
    · intro k
      let q := (index m n).symm k.down.val
      have hq : index m n q = k.down.val := (index m n).apply_symm_apply _
      have zq : z p A q = X k := by
        simp only [z, hq, dite_eq_right k.down.property]
      change (d.inv ≫ r ≫ e.hom).appTop ((Scheme.ΓSpecIso _).inv (X k)) =
        (Spec.map g).appTop ((Scheme.ΓSpecIso _).inv (X k))
      rw [← zq, specMap_appTop, ← hz, ← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop]
      have eqcomp : (d.inv ≫ r ≫ e.hom) ≫ e.inv = d.inv ≫ r := by
        calc
          _ = d.inv ≫ r ≫ e.hom ≫ e.inv := by rw [Category.assoc, Category.assoc]
          _ = _ := congrArg (fun t => d.inv ≫ t) (show r ≫ e.hom ≫ e.inv = r by rw [e.hom_inv_id, Category.comp_id])
      rw [eqcomp, Scheme.Hom.comp_appTop, CommRingCat.comp_apply]
      have eqr : r.appTop (U.topIso.inv (E.coord i₀ (index m n q))) =
          W.topIso.inv ((pr₁ (Spec A) m n).appLE _ _ inf_le_left (C.coord p.1 q.1) *
            (pr₂ (Spec A) m n).appLE _ _ inf_le_right (D.coord p.2 q.2)) := by
        change (f.left.resLE U W h.le).app ⊤ _ = _
        rw [Scheme.Hom.resLE_app_top]
        simp only [CommRingCat.comp_apply, CommRingCat.hom_inv_apply]
        exact congrArg (fun x => W.topIso.inv x) (hfcoord q)
      rw [eqr, map_mul, map_mul, hx, hy, ← map_mul]
      exact congrArg (fun z => (Scheme.ΓSpecIso _).inv z) (chartHom_z p A q).symm
  rw [← heq, Iso.hom_inv_id_assoc]

private theorem affine_closed (A : CommRingCat.{u})
    {C : StandardCharts (Spec A) m} {D : StandardCharts (Spec A) n}
    {E : StandardCharts (Spec A) (dimension m n)}
    {f : product (Spec A) m n ⟶ projectiveSpace (Spec A) (dimension m n)}
    (hf : HasSegreCharts C D E f) : IsClosedImmersion f.left := by
  apply IsZariskiLocalAtTarget.of_iSup_eq_top (P := @IsClosedImmersion) E.opens E.cover
  intro k
  let p := (index m n).symm k
  have hk : index m n p = k := (index m n).apply_symm_apply k
  rw [← hk]
  obtain ⟨h, e, d, eq, -, -, -⟩ := affine_chart_models A hf p
  have hc := specMap_surj_closed _ e d _ eq (chartHom_surjective p A)
  have hc' := (Scheme.Hom.resLE_congr f.left h.le rfl h @IsClosedImmersion).mp hc
  simpa only [Scheme.Hom.resLE_eq_morphismRestrict] using hc'

theorem affineChart : AffineChartStatement.{u} := by
  intro A m n C D E f hf p
  obtain ⟨h, e, d, eq, hz, hx, hy⟩ := affine_chart_models A hf p
  refine ⟨h, e, d, eq, hz, hx, hy, fun hAff => ?_⟩
  have := affine_closed A hf
  rw [Scheme.Hom.ker_apply]
  let U := E.opens (index m n p)
  let W := productOpen p C D
  let g := CommRingCat.ofHom (chartHom p A).toRingHom
  let a := (Scheme.ΓSpecIso _).inv ≫ e.hom.appTop ≫ U.topIso.hom
  let b := (Scheme.ΓSpecIso _).inv ≫ d.hom.appTop ≫ W.topIso.hom
  have hr : a ≫ f.left.appLE U W h.le = g ≫ b := by
    have eq' := congrArg Scheme.Hom.appTop eq
    simp only [Scheme.Hom.comp_appTop] at eq'
    have er : (f.left.resLE U W h.le).appTop =
      U.topIso.hom ≫ f.left.appLE U W h.le ≫ W.topIso.inv := Scheme.Hom.resLE_app_top f.left h.le
    rw [er] at eq'
    change e.hom.appTop ≫ U.topIso.hom ≫ f.left.appLE U W h.le ≫ W.topIso.inv =
      (Spec.map g).appTop ≫ d.hom.appTop at eq'
    rw [← cancel_mono W.topIso.inv]
    simp only [a, b, Category.assoc, Iso.hom_inv_id, Category.comp_id]
    rw [eq', ← Scheme.ΓSpecIso_inv_naturality_assoc]
  have aSurj : Function.Surjective a := (ConcreteCategory.bijective_of_isIso a).surjective
  have bInj : Function.Injective b := (ConcreteCategory.bijective_of_isIso b).injective
  have hmap : RingHom.ker (f.left.appLE U W h.le).hom =
      (RingHom.ker (chartHom p A).toRingHom).map a.hom := by
    ext t
    obtain ⟨s, rfl⟩ := aSurj t
    rw [Ideal.mem_map_iff_of_surjective a.hom aSurj]
    rw [RingHom.mem_ker]
    change f.left.appLE U W h.le (a s) = 0 ↔ ∃ r, r ∈ _ ∧ a r = a s
    have eqs : f.left.appLE U W h.le (a s) = b (g s) :=
      congrArg (fun t : _ ⟶ Γ((product (Spec A) m n).left, W) => t s) hr
    have hb0 : b (0 : MvPolynomial (ProductIndex.{u} p) A) = 0 := map_zero b.hom
    rw [eqs, ← hb0, bInj.eq_iff]
    refine ⟨fun hs => ⟨s, hs, rfl⟩, ?_⟩
    rintro ⟨r, hr, eqr⟩
    have e := (ConcreteCategory.bijective_of_isIso a).injective eqr
    exact e ▸ hr
  let j : Γ((product (Spec A) m n).left, W) ⟶ Γ((product (Spec A) m n).left, f.left ⁻¹ᵁ U) :=
    (product (Spec A) m n).left.presheaf.map (homOfLE h.ge).op
  have Ueq : f.left.app U = f.left.appLE U W h.le ≫ j :=
    f.left.app_eq_appLE.trans (f.left.appLE_map h.le (homOfLE h.ge).op).symm
  have : IsIso j := by
    have eqj : (homOfLE h.ge : f.left ⁻¹ᵁ U ⟶ W) = eqToHom h.symm := Subsingleton.elim _ _
    dsimp only [j]
    rw [eqj]
    infer_instance
  change RingHom.ker (f.left.app U).hom = (minorsIdeal p A).map a.hom
  rw [Ueq, CommRingCat.hom_comp, RingHom.ker_comp_of_injective _
    (ConcreteCategory.bijective_of_isIso j).injective,
    hmap, (chartAlgebra p A).2.2.1, (chartAlgebra p A).2.2.2]

theorem closedImmersion : ClosedImmersionStatement.{u} := by
  intro S m n C D E f hf
  let P := (projectiveSpace S (dimension m n))
  let 𝒰 := S.affineCover.pullback₁ P.hom
  apply IsZariskiLocalAtTarget.of_openCover (P := @IsClosedImmersion) 𝒰
  intro i
  change S at i
  let A : CommRingCat.{u} := (S.local_affine i).choose_spec.choose
  let k : Spec A ⟶ S := S.affineCover.f i
  let C' := Classical.choice (RelativeProjectiveSpace.standardCharts (Spec A) m)
  let D' := Classical.choice (RelativeProjectiveSpace.standardCharts (Spec A) n)
  let E' := Classical.choice (RelativeProjectiveSpace.standardCharts (Spec A) (dimension m n))
  obtain ⟨_, _, _, f', _, _, _, _, hf'⟩ := construction C' D' E'
  obtain ⟨_, _, g₃, g, _, _, hg₃, _, _, h⟩ := baseChange k C D E C' D' E' f f' hf hf'
  have hc := affine_closed A hf'
  let e := hg₃.1.isoPullback
  have eq : g₃ = e.hom ≫ pullback.fst P.hom k := hg₃.1.isoPullback_hom_fst.symm
  have hc' : IsClosedImmersion (f'.left ≫ e.hom) :=
    (MorphismProperty.cancel_right_of_respectsIso (P := @IsClosedImmersion) _ _).mpr hc
  have hcmp : IsPullback g (f'.left ≫ e.hom) f.left (𝒰.f i) := by
    apply h.of_iso (Iso.refl _) (Iso.refl _) e (Iso.refl _)
    · simp
    · simp
    · simp
    · change g₃ = e.hom ≫ pullback.fst P.hom k
      exact eq
  exact (MorphismProperty.arrow_mk_iso_iff @IsClosedImmersion
    (Arrow.isoMk hcmp.isoPullback (Iso.refl _) (by
      change hcmp.isoPullback.hom ≫ pullback.snd f.left (𝒰.f i) = (f'.left ≫ e.hom) ≫ 𝟙 _
      rw [Category.comp_id]
      exact hcmp.isoPullback_hom_snd))).mp hc'


theorem image : ImageStatement.{u} := by
  intro S m n C D E f hf
  have := closedImmersion C D E f hf
  refine ⟨⟨asIso f.left.toImage, f.left.toImage_imageι⟩, ?_⟩
  intro A b hb C' D' E'
  obtain ⟨_, _, _, f', _, _, _, _, hf'⟩ := construction C' D' E'
  obtain ⟨_, _, t, g, _, _, ht, _, _, hg⟩ := baseChange b C D E C' D' E' f f' hf hf'
  have htOpen : IsOpenImmersion t := MorphismProperty.of_isPullback ht.1.flip hb
  refine ⟨f', g, t, htOpen, hf', ht, hg, fun p => ?_⟩
  obtain ⟨_, e, _, _, hz, _, _, hKer⟩ := affineChart A C' D' E' f' hf' p
  have hU : IsAffineOpen (E'.opens (index m n p)) := IsAffine.of_isIso e.hom
  refine ⟨hU, e, hz, ?_⟩
  exact (Scheme.ker_ideal_of_isPullback_of_isOpenImmersion f.left f'.left g t
    hg.flip ⟨_, hU⟩).symm.trans (hKer hU)

end

end SchemeFoundations.SegreClosedImmersion
