import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Topology.NerveMonodromy
import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.HomotopyColimit
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.CategoryTheory.ConnectedComponents
import Batteries.Tactic.OpenPrivate

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite Convexity Set Topology
open scoped BigOperators Simplicial

universe u

namespace KTheoryFoundations.NerveMonodromy

set_option backward.isDefEq.respectTransparency false

open KTheoryFoundations.Topology
open private discreteConstantRealizationIso discreteConstantRealizationIso_hom
  nerveLabelMap discrete_eq_of_joined from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.HomotopyColimit
open private realizationLift realizationLift_chart realizationChart
  realizationChart_naturality realizationChart_continuous_iff realizationChart_map
  from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.Realization

private theorem zigzag_of_classifying_pathConnected {D : Type u} [Category.{u} D]
    [PathConnectedSpace (realization.obj (nerve D))] (x y : D) : Zigzag x y := by
  let A := CategoryTheory.ConnectedComponents D
  let P : D ⥤ Discrete A := CategoryTheory.ConnectedComponents.functorToDiscrete A id
  let e := discreteConstantRealizationIso A
  let f := realization.map (nerveLabelMap P) ≫ e.inv
  have h (d : D) : f (vertex (ComposableArrows.mk₀ d)) = Quotient.mk (Zigzag.setoid D) d := by
    change e.inv (realization.map (nerveLabelMap P) (vertex (ComposableArrows.mk₀ d))) = _
    rw [vertexNaturality]
    change e.inv (vertex (X := (Functor.const SimplexCategoryᵒᵖ).obj A) (P.obj d).as) = _
    rw [← discreteConstantRealizationIso_hom]
    exact e.hom_inv_id_apply _
  change (Zigzag.setoid D).r x y
  apply Quotient.exact
  rw [← h x, ← h y]
  exact discrete_eq_of_joined ((PathConnectedSpace.joined _ _).map f.hom.continuous)

private theorem freeGroupoid_hom_nonempty {D : Type u} [Category.{u} D]
    [PathConnectedSpace (realization.obj (nerve D))] (x y : FreeGroupoid D) :
    Nonempty (x ⟶ y) := by
  obtain ⟨x, rfl⟩ := FreeGroupoid.of_obj_bijective.2 x
  obtain ⟨y, rfl⟩ := FreeGroupoid.of_obj_bijective.2 y
  have h := zigzag_obj_of_zigzag (FreeGroupoid.of D) (zigzag_of_classifying_pathConnected x y)
  generalize (FreeGroupoid.of D).obj x = a at h ⊢
  generalize (FreeGroupoid.of D).obj y = b at h ⊢
  induction h with
  | refl => exact ⟨𝟙 _⟩
  | tail _ step ih =>
    obtain ⟨f⟩ := ih
    obtain ⟨⟨g⟩⟩ | ⟨⟨g⟩⟩ := step
    · exact ⟨f ≫ g⟩
    · exact ⟨f ≫ inv g⟩

section IntervalWeights

variable {I J : Type*} [LinearOrder I] [LinearOrder J] [LocallyFiniteOrderBot I] [LocallyFiniteOrderBot J]

/-- The contribution of an interval with endpoints the two cumulative sums. -/
private def intervalWeight (clip : ℝ → ℝ) (w : I → ℝ) (i : I) : ℝ :=
  clip (∑ k ∈ Finset.Iic i, w k) - clip (∑ k ∈ Finset.Iio i, w k)

private theorem sum_intervalWeight_lower (clip : ℝ → ℝ) (w : I → ℝ) (s : Finset I) :
    (∀ ⦃i j⦄, j ∈ s → i ≤ j → i ∈ s) →
    ∑ i ∈ s, intervalWeight clip w i = clip (∑ i ∈ s, w i) - clip 0 := by
  induction s using Finset.induction_on_max with
  | empty => simp
  | insert a s hmax ih =>
    intro hs
    have ha : a ∉ s := fun h ↦ (hmax _ h).false
    have he : Finset.Iio a = s := by
      ext i
      simp only [Finset.mem_Iio]
      refine ⟨fun hi ↦ ?_, hmax i⟩
      exact (Finset.mem_insert.mp (hs (Finset.mem_insert_self a s) hi.le)).resolve_left hi.ne
    have hl : ∀ ⦃i j⦄, j ∈ s → i ≤ j → i ∈ s := by
      rw [← he]
      simp only [Finset.mem_Iio]
      exact fun _ _ hj hij ↦ hij.trans_lt hj
    rw [Finset.sum_insert ha, ih hl, intervalWeight, ← Finset.Iio_insert, he,
      Finset.sum_insert ha]
    ring

private theorem sum_intervalWeight_image_lower [Fintype I] [Fintype J]
    (f : I → J) (hf : Monotone f) (clip : ℝ → ℝ) (w : I → ℝ)
    (s : Finset J) (hs : ∀ ⦃i j⦄, j ∈ s → i ≤ j → i ∈ s) :
    ∑ j ∈ s, ∑ i ∈ Finset.univ with f i = j, intervalWeight clip w i =
      ∑ j ∈ s, intervalWeight clip (fun j ↦ ∑ i ∈ Finset.univ with f i = j, w i) j := by
  classical
  rw [Finset.sum_fiberwise_eq_sum_filter, sum_intervalWeight_lower, sum_intervalWeight_lower _ _ _ hs,
    Finset.sum_fiberwise_eq_sum_filter]
  intro i j hj hij
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
  exact hs hj (hf hij)

private theorem intervalWeight_pushforward [Fintype I] [Fintype J]
    (f : I → J) (hf : Monotone f) (clip : ℝ → ℝ) (w : I → ℝ) (j : J) :
    ∑ i ∈ Finset.univ with f i = j, intervalWeight clip w i =
      intervalWeight clip (fun j ↦ ∑ i ∈ Finset.univ with f i = j, w i) j := by
  have hlo := sum_intervalWeight_image_lower f hf clip w (Finset.Iio j) (by
    simpa only [Finset.mem_Iio] using
      (fun (i k : J) (hk : k < j) (hik : i ≤ k) ↦ hik.trans_lt hk))
  have hhi := sum_intervalWeight_image_lower f hf clip w (Finset.Iic j) (by
    simpa only [Finset.mem_Iic] using
      (fun (i k : J) (hk : k ≤ j) (hik : i ≤ k) ↦ hik.trans hk))
  rw [← Finset.Iio_insert, Finset.sum_insert Finset.notMem_Iio_self,
    Finset.sum_insert Finset.notMem_Iio_self, hlo] at hhi
  exact add_right_cancel hhi

end IntervalWeights

section VertexWeights

variable {C : Type u} [Category.{u} C]

private def clamp (a b t : ℝ) : ℝ := min (max a t) b

private theorem clamp_monotone (a b : ℝ) : Monotone (clamp a b) :=
  fun _ _ h ↦ min_le_min (max_le_max le_rfl h) le_rfl

private theorem intervalWeight_nonneg {n : SimplexCategory} (a b : ℝ)
    (t : StdSimplex ℝ (Fin (n.len + 1))) (i : Fin (n.len + 1)) :
    0 ≤ intervalWeight (clamp a b) t.weights i := by
  apply sub_nonneg.mpr
  apply clamp_monotone
  exact Finset.sum_le_sum_of_subset_of_nonneg Finset.Iio_subset_Iic_self
    (fun j _ _ ↦ t.nonneg j)

private theorem intervalWeight_total {n : SimplexCategory} {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1)
    (t : StdSimplex ℝ (Fin (n.len + 1))) :
    ∑ i, intervalWeight (clamp a b) t.weights i = b - a := by
  rw [sum_intervalWeight_lower _ _ _ (by simp)]
  simp [t.total_of_fintype, clamp, max_eq_left ha, min_eq_left hab,
    max_eq_right (hab.trans hb), min_eq_right hb]

private theorem simplex_map_weights {n m : SimplexCategory} (f : m ⟶ n)
    (t : StdSimplex ℝ (Fin (m.len + 1))) (j : Fin (n.len + 1)) :
    (t.map f).weights j = ∑ i ∈ Finset.univ with f.toOrderHom i = j, t.weights i := by
  change (t.map f.toOrderHom).weights j = _
  rw [StdSimplex.weights_map, Finsupp.mapDomain_fintype, Finsupp.coe_finsetSum, Finset.sum_apply,
    ← Finset.sum_eq_of_subset (s₁ := { i | f.toOrderHom i = j}) (by simp)
      _ (fun i _ hi ↦ Finsupp.single_eq_of_ne' (by simpa using hi))]
  refine Finset.sum_congr rfl (fun i hi ↦ ?_)
  obtain rfl : f.toOrderHom i = j := by simpa using hi
  simp

open Classical in
private def vertexWeightOnChart (a b : ℝ) (v : C) {n : SimplexCategory}
    (c : (nerve C).obj (op n)) (t : StdSimplex ℝ (Fin (n.len + 1))) : ℝ :=
  ∑ i ∈ Finset.univ with c.obj i = v, intervalWeight (clamp a b) t.weights i

private theorem vertexWeightOnChart_map (a b : ℝ) (v : C) {n m : SimplexCategory}
    (f : m ⟶ n) (c : (nerve C).obj (op n)) (t : StdSimplex ℝ (Fin (m.len + 1))) :
    vertexWeightOnChart a b v ((nerve C).map f.op c) t =
      vertexWeightOnChart a b v c (t.map f) := by
  classical
  unfold vertexWeightOnChart
  change ∑ i ∈ Finset.univ with c.obj (f.toOrderHom i) = v,
      intervalWeight (clamp a b) t.weights i = _
  have h := Finset.sum_fiberwise_eq_sum_filter Finset.univ
    (Finset.univ.filter fun j ↦ c.obj j = v) f.toOrderHom (intervalWeight (clamp a b) t.weights)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h
  rw [← h]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [intervalWeight_pushforward f.toOrderHom f.toOrderHom.monotone,
    show (fun j ↦ ∑ i ∈ Finset.univ with f.toOrderHom i = j, t.weights i) =
      (t.map f).weights from funext fun j ↦ (simplex_map_weights f t j).symm]

/-- How much of the marked interval has the specified vertex label. -/
private def vertexWeight (a b : ℝ) (v : C) : realization.obj (nerve C) → ℝ :=
  realizationLift (nerve C) (vertexWeightOnChart a b v) (vertexWeightOnChart_map a b v)

private theorem vertexWeight_chart (a b : ℝ) (v : C) {n : SimplexCategory}
    (c : (nerve C).obj (op n)) (t : StdSimplex ℝ (Fin (n.len + 1))) :
    vertexWeight a b v (realizationChart c t) = vertexWeightOnChart a b v c t :=
  realizationLift_chart _ _ _ _

private theorem continuous_vertexWeight (a b : ℝ) (v : C) :
    Continuous (vertexWeight a b v) := by
  classical
  apply (realizationChart_continuous_iff _ _).2
  intro n c
  change Continuous (fun t ↦ vertexWeight a b v (realizationChart c t))
  simp only [vertexWeight_chart, vertexWeightOnChart, intervalWeight, clamp]
  fun_prop

end VertexWeights

section Cover

variable {D : Type u} [Category.{u} D] (d : D)

private abbrev imageOf (x : D) : FreeGroupoid D := (FreeGroupoid.of D).obj x

private def transport : D ⥤ Type u where
  obj x := imageOf d ⟶ imageOf x
  map f := ↾fun p ↦ p ≫ FreeGroupoid.homMk f
  map_id x := by
    apply ConcreteCategory.hom_ext
    intro p
    change p ≫ (FreeGroupoid.of D).map (𝟙 x) = p
    rw [(FreeGroupoid.of D).map_id, Category.comp_id]
  map_comp f g := by
    apply ConcreteCategory.hom_ext
    intro p
    change p ≫ (FreeGroupoid.of D).map (f ≫ g) =
      (p ≫ (FreeGroupoid.of D).map f) ≫ (FreeGroupoid.of D).map g
    rw [Functor.map_comp, Category.assoc]

private abbrev Lifted := (transport d).Elements

private abbrev forget : Lifted d ⥤ D := Functor.Elements.π (transport d)

private abbrev Deck := Aut (imageOf d)

private theorem forget_eqToHom {x y : Lifted d} (e : x = y) (h : x.obj = y.obj) :
    (eqToHom e).hom = eqToHom h := by
  cases e
  rfl

private def translate (g : Deck d) : Lifted d ⥤ Lifted d where
  obj x := ⟨g.asIso.inv ≫ x.val⟩
  map f := ⟨f.hom, by
    change (g.asIso.inv ≫ _) ≫ FreeGroupoid.homMk _ = _
    rename_i x y
    have h : x.val ≫ FreeGroupoid.homMk f.hom = y.val := f.map_val
    exact (Category.assoc _ _ _).trans (congrArg (fun k ↦ g.asIso.inv ≫ k) h)⟩
  map_id _ := Functor.Elements.hom_ext rfl
  map_comp _ _ := Functor.Elements.hom_ext rfl

private theorem translate_forget (g : Deck d) : translate d g ⋙ forget d = forget d := rfl

private theorem translate_one : translate d 1 = 𝟭 (Lifted d) := by
  have h (x : Lifted d) : (translate d 1).obj x = x := by
    exact congrArg (fun k ↦ (⟨k⟩ : Lifted d)) (Category.id_comp (X := imageOf d) x.val)
  refine CategoryTheory.Functor.ext h (fun x y f ↦ ?_)
  apply Functor.Elements.hom_ext
  change f.hom = ((eqToHom (h x) ≫ f ≫ eqToHom (h y).symm) :
    (translate d 1).obj x ⟶ (translate d 1).obj y).hom
  simp only [Functor.Elements.comp_hom, forget_eqToHom d (h x) rfl,
    forget_eqToHom d (h y).symm rfl, eqToHom_refl, Category.id_comp, Category.comp_id]

private theorem translate_mul (g h : Deck d) :
    translate d (g * h) = translate d h ⋙ translate d g := by
  have e (x : Lifted d) :
      (translate d (g * h)).obj x = (translate d h ⋙ translate d g).obj x := by
    exact congrArg (fun k ↦ (⟨k⟩ : Lifted d))
      (Category.assoc g.asIso.inv h.asIso.inv x.val)
  refine CategoryTheory.Functor.ext e (fun x y f ↦ ?_)
  apply Functor.Elements.hom_ext
  change f.hom = ((eqToHom (e x) ≫ (translate d h ⋙ translate d g).map f ≫
    eqToHom (e y).symm) : (translate d (g * h)).obj x ⟶ (translate d (g * h)).obj y).hom
  simp only [Functor.Elements.comp_hom, forget_eqToHom d (e x) rfl,
    forget_eqToHom d (e y).symm rfl, eqToHom_refl, Category.id_comp, Category.comp_id]
  rfl

private abbrev liftedSpace := realization.obj (nerve (Lifted d))

private abbrev coveringMap : liftedSpace d ⟶ realization.obj (nerve D) :=
  realization.map (nerveMap (forget d))

private theorem nerveMap_comp {A B C : Type u} [Category.{u} A] [Category.{u} B] [Category.{u} C]
    (F : A ⥤ B) (G : B ⥤ C) : nerveMap (F ⋙ G) = nerveMap F ≫ nerveMap G := rfl

private instance deckMulAction : MulAction (Deck d) (liftedSpace d) where
  smul g z := realization.map (nerveMap (translate d g)) z
  one_smul z := by
    change realization.map (nerveMap (translate d 1)) z = z
    rw [translate_one]
    exact ConcreteCategory.congr_hom (realization.map_id _) z
  mul_smul g h z := by
    change realization.map (nerveMap (translate d (g * h))) z = _
    rw [translate_mul, nerveMap_comp, realization.map_comp]
    rfl

private theorem smul_chart (g : Deck d) {n : SimplexCategory}
    (c : (nerve (Lifted d)).obj (op n)) (t : StdSimplex ℝ (Fin (n.len + 1))) :
    g • realizationChart c t = realizationChart (c ⋙ translate d g) t :=
  realizationChart_naturality (nerveMap (translate d g)) c t

private theorem coveringMap_smul (g : Deck d) (z : liftedSpace d) :
    coveringMap d (g • z) = coveringMap d z := by
  change (realization.map (nerveMap (translate d g)) ≫ coveringMap d) z = _
  rw [← realization.map_comp, ← nerveMap_comp, translate_forget]

/-- A lift of a string is determined by its initial label. -/
private def liftString {n : SimplexCategory} (c : (nerve D).obj (op n))
    (r : imageOf d ⟶ imageOf c.left) : (nerve (Lifted d)).obj (op n) where
  obj i := ⟨r ≫ FreeGroupoid.homMk (c.map (homOfLE (Fin.zero_le i)))⟩
  map f := ⟨c.map f, by
    change (_ ≫ _) ≫ FreeGroupoid.homMk _ = _
    rw [Category.assoc, ← (FreeGroupoid.of D).map_comp, ← c.map_comp]
    rfl⟩
  map_id _ := Functor.Elements.hom_ext (c.map_id _)
  map_comp _ _ := Functor.Elements.hom_ext (c.map_comp _ _)

private theorem liftString_recovers {n : SimplexCategory} (c : (nerve (Lifted d)).obj (op n)) :
    liftString d (c ⋙ forget d) c.left.val = c := by
  have e (i : Fin (n.len + 1)) : (liftString d (c ⋙ forget d) c.left.val).obj i = c.obj i := by
    change (⟨_⟩ : Lifted d) = c.obj i
    have h := (c.map (homOfLE (Fin.zero_le i))).map_val
    change c.left.val ≫ FreeGroupoid.homMk (c.map (homOfLE (Fin.zero_le i))).hom = _ at h
    exact congrArg (fun k ↦ (⟨k⟩ : Lifted d)) h
  refine CategoryTheory.Functor.ext e (fun i j f ↦ ?_)
  apply Functor.Elements.hom_ext
  change (c.map f).hom = (eqToHom (e i) ≫ c.map f ≫ eqToHom (e j).symm).hom
  simp only [Functor.Elements.comp_hom, forget_eqToHom d (e i) rfl,
    forget_eqToHom d (e j).symm rfl, eqToHom_refl, Category.id_comp, Category.comp_id]

private theorem liftString_translate {n : SimplexCategory} (c : (nerve D).obj (op n))
    (r : imageOf d ⟶ imageOf c.left) (g : Deck d) :
    liftString d c r ⋙ translate d g = liftString d c (g.asIso.inv ≫ r) := by
  have e (i : Fin (n.len + 1)) :
      (liftString d c r ⋙ translate d g).obj i = (liftString d c (g.asIso.inv ≫ r)).obj i := by
    exact congrArg (fun k ↦ (⟨k⟩ : Lifted d)) (Category.assoc _ _ _).symm
  refine CategoryTheory.Functor.ext e (fun i j f ↦ ?_)
  apply Functor.Elements.hom_ext
  change c.map f = (eqToHom (e i) ≫ (liftString d c (g.asIso.inv ≫ r)).map f ≫
    eqToHom (e j).symm).hom
  simp only [Functor.Elements.comp_hom, forget_eqToHom d (e i) rfl,
    forget_eqToHom d (e j).symm rfl, eqToHom_refl, Category.id_comp, Category.comp_id]
  rfl

private theorem labels_transitive {x : D} (r s : imageOf d ⟶ imageOf x) :
    ∃ g : Deck d, g.asIso.inv ≫ r = s := by
  refine ⟨Aut.of (asIso (s ≫ inv r)).symm, ?_⟩
  change (s ≫ inv r) ≫ r = s
  rw [Category.assoc, IsIso.inv_hom_id, Category.comp_id]

private theorem translate_obj_free (g : Deck d) (x : Lifted d)
    (h : (translate d g).obj x = x) : g = 1 := by
  have he : g.asIso.inv ≫ x.val = x.val := by
    have e := congrArg (fun y : Lifted d ↦ (⟨y.obj, y.val⟩ :
      Σ x : D, imageOf d ⟶ imageOf x)) h
    exact eq_of_heq (Sigma.mk.inj_iff.mp e).2
  have hc : g.asIso.inv = 𝟙 _ := by
    let r : imageOf d ⟶ imageOf x.obj := x.val
    have e := congrArg (fun k ↦ k ≫ inv r) he
    change (g.asIso.inv ≫ r) ≫ inv r = r ≫ inv r at e
    rwa [Category.assoc, IsIso.hom_inv_id, Category.comp_id] at e
  have hsymm : g.asIso.symm = (1 : Deck d).asIso.symm := Iso.ext hc
  exact congrArg (fun i ↦ Aut.of i.symm) hsymm

section Orbit

variable [PathConnectedSpace (realization.obj (nerve D))]

private def initialLabel {n : SimplexCategory} (c : (nerve D).obj (op n)) :
    imageOf d ⟶ imageOf c.left :=
  (freeGroupoid_hom_nonempty (imageOf d) (imageOf c.left)).some

private abbrev orbitSetoid := MulAction.orbitRel (Deck d) (liftedSpace d)

private def orbitOnChart {n : SimplexCategory} (c : (nerve D).obj (op n))
    (t : StdSimplex ℝ (Fin (n.len + 1))) : Quotient (orbitSetoid d) :=
  Quotient.mk _ (realizationChart (liftString d c (initialLabel d c)) t)

private theorem orbitOnChart_lift {n : SimplexCategory} (c : (nerve (Lifted d)).obj (op n))
    (t : StdSimplex ℝ (Fin (n.len + 1))) :
    orbitOnChart d (c ⋙ forget d) t = Quotient.mk (orbitSetoid d) (realizationChart c t) := by
  let a := c ⋙ forget d
  obtain ⟨g, hg⟩ := labels_transitive d c.left.val (initialLabel d a)
  apply Quotient.sound
  refine ⟨g, ?_⟩
  change g • realizationChart c t = realizationChart (liftString d a (initialLabel d a)) t
  rw [smul_chart]
  have h : c ⋙ translate d g = liftString d a (initialLabel d a) := by
    calc
      c ⋙ translate d g = liftString d a c.left.val ⋙ translate d g :=
        congrArg (fun b ↦ b ⋙ translate d g) (liftString_recovers d c).symm
      _ = liftString d a (g.asIso.inv ≫ c.left.val) := liftString_translate d a _ g
      _ = _ := congrArg (liftString d a) hg
  exact congrArg (fun b ↦ realizationChart b t) h

private theorem orbitOnChart_map {n m : SimplexCategory} (f : m ⟶ n)
    (c : (nerve D).obj (op n)) (t : StdSimplex ℝ (Fin (m.len + 1))) :
    orbitOnChart d ((nerve D).map f.op c) t = orbitOnChart d c (t.map f) := by
  let b := liftString d c (initialLabel d c)
  have he : (nerve D).map f.op c =
      (nerve (Lifted d)).map f.op b ⋙ forget d := rfl
  rw [he, orbitOnChart_lift, realizationChart_map]
  rfl

private def orbitAt : realization.obj (nerve D) → Quotient (orbitSetoid d) :=
  realizationLift _ (orbitOnChart d) (orbitOnChart_map d)

private theorem orbitAt_coveringMap (z : liftedSpace d) :
    orbitAt d (coveringMap d z) = Quotient.mk (orbitSetoid d) z := by
  obtain ⟨n, c, ⟨t⟩, rfl⟩ := exists_simplexMap_eq (nerve (Lifted d)) z
  change orbitAt d (coveringMap d (realizationChart c t)) = _
  rw [realizationChart_naturality]
  exact (realizationLift_chart _ _ _ _).trans (orbitOnChart_lift d c t)

private theorem coveringMap_eq_iff_orbit (x y : liftedSpace d) :
    coveringMap d x = coveringMap d y ↔ x ∈ MulAction.orbit (Deck d) y := by
  constructor
  · intro h
    apply Quotient.exact (s := orbitSetoid d)
    rw [← orbitAt_coveringMap d x, ← orbitAt_coveringMap d y, h]
  · rintro ⟨g, rfl⟩
    exact coveringMap_smul d g y

private theorem coveringMap_isQuotientMap : IsQuotientMap (coveringMap d) := by
  constructor
  · refine isCoinducing_iff.mpr fun U ↦ ⟨fun hU ↦ ?_, fun h ↦ h.preimage
      (coveringMap d).hom.continuous⟩
    apply (TopCat.isOpen_iff_of_isColimit _ (realizationCoconeIsColimit (nerve D)) U).mpr
    intro j
    let c := j.unop.val
    let b := liftString d c (initialLabel d c)
    have h : simplexMap b ≫ coveringMap d = simplexMap c :=
      simplexMapNaturality (nerveMap (forget d)) b
    change IsOpen (simplexMap c ⁻¹' U)
    rw [← h]
    exact hU.preimage (simplexMap b).hom.continuous
  · intro z
    obtain ⟨n, c, t, rfl⟩ := exists_simplexMap_eq (nerve D) z
    let b := liftString d c (initialLabel d c)
    refine ⟨simplexMap b t, ?_⟩
    exact ConcreteCategory.congr_hom (simplexMapNaturality (nerveMap (forget d)) b) t

end Orbit

private theorem deck_disjoint_neighborhood (z : liftedSpace d) :
    ∃ U ∈ 𝓝 z, ∀ g : Deck d,
      (((g • ·) : liftedSpace d → liftedSpace d) '' U ∩ U).Nonempty → g = 1 := by
  classical
  obtain ⟨n, c, ⟨t⟩, rfl⟩ := exists_simplexMap_eq (nerve (Lifted d)) z
  change ∃ U ∈ 𝓝 (realizationChart c t), _
  have hex : ∃ i, 0 < t.weights i := by
    by_contra! h
    have he (i) : t.weights i = 0 := le_antisymm (h i) (t.nonneg i)
    exact zero_ne_one ((by simp [he] : ∑ i, t.weights i = 0).symm.trans t.total_of_fintype)
  obtain ⟨i, hi⟩ := hex
  let a := ∑ j ∈ Finset.Iio i, t.weights j
  let b := ∑ j ∈ Finset.Iic i, t.weights j
  have ha : 0 ≤ a := Finset.sum_nonneg fun j _ ↦ t.nonneg j
  have hb : b ≤ 1 := by
    rw [← t.total_of_fintype]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun j _ _ ↦ t.nonneg j)
  have hab : a < b := by
    change a < ∑ j ∈ Finset.Iic i, t.weights j
    rw [← Finset.Iio_insert, Finset.sum_insert Finset.notMem_Iio_self]
    linarith
  let v := c.obj i
  let U : Set (liftedSpace d) := {p | (b - a) / 2 < vertexWeight a b v p}
  have hopen : IsOpen U := isOpen_lt continuous_const (continuous_vertexWeight a b v)
  have hmem : realizationChart c t ∈ U := by
    change (b - a) / 2 < vertexWeight a b v (realizationChart c t)
    rw [vertexWeight_chart, vertexWeightOnChart]
    have hm : intervalWeight (clamp a b) t.weights i ≤
        ∑ j ∈ Finset.univ with c.obj j = v, intervalWeight (clamp a b) t.weights j :=
      Finset.single_le_sum (fun j _ ↦ intervalWeight_nonneg a b t j) (by simp [v])
    change clamp a b b - clamp a b a ≤ _ at hm
    simp only [clamp, max_eq_right hab.le, max_self, min_self, min_eq_left hab.le] at hm
    linarith
  refine ⟨U, hopen.mem_nhds hmem, ?_⟩
  intro g hg
  by_contra hne
  obtain ⟨_, ⟨p, hp, rfl⟩, hgp⟩ := hg
  obtain ⟨m, e, ⟨s⟩, rfl⟩ := exists_simplexMap_eq (nerve (Lifted d)) p
  change (b - a) / 2 < vertexWeight a b v (realizationChart e s) at hp
  change (b - a) / 2 < vertexWeight a b v (g • realizationChart e s) at hgp
  rw [smul_chart, vertexWeight_chart, vertexWeightOnChart] at hgp
  rw [vertexWeight_chart, vertexWeightOnChart] at hp
  let S := Finset.univ.filter fun j ↦ e.obj j = v
  let T := Finset.univ.filter fun j ↦ (e ⋙ translate d g).obj j = v
  have hd : Disjoint S T := by
    refine Finset.disjoint_left.mpr fun j hj h' ↦ hne ?_
    have h₁ : e.obj j = v := (Finset.mem_filter.mp hj).2
    have h₂ : (translate d g).obj (e.obj j) = v := (Finset.mem_filter.mp h').2
    exact translate_obj_free d g _ (h₂.trans h₁.symm)
  let w := intervalWeight (clamp a b) s.weights
  have hsum : (∑ j ∈ S, w j) + (∑ j ∈ T, w j) ≤ b - a := by
    rw [← Finset.sum_union hd, ← intervalWeight_total ha hab.le hb s]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun j _ _ ↦ intervalWeight_nonneg a b s j)
  change (b - a) / 2 < ∑ j ∈ S, w j at hp
  change (b - a) / 2 < ∑ j ∈ T, w j at hgp
  linarith

private theorem coveringMap_isQuotientCoveringMap
    [PathConnectedSpace (realization.obj (nerve D))] :
    IsQuotientCoveringMap (coveringMap d) (Deck d) where
  __ := coveringMap_isQuotientMap d
  continuous_const_smul g := (realization.map (nerveMap (translate d g))).hom.continuous
  apply_eq_iff_mem_orbit := coveringMap_eq_iff_orbit d _ _
  disjoint := deck_disjoint_neighborhood d

private def labeledObject {x : FreeGroupoid D} (r : imageOf d ⟶ x) : Lifted d :=
  (transport d).elementsMk x.as.as r

private abbrev labeledVertex {x : FreeGroupoid D} (r : imageOf d ⟶ x) : liftedSpace d :=
  classifyingVertex (labeledObject d r)

/-- Each generator of the groupoid produces an edge between the corresponding
labels. Inverse generators traverse those edges in the reverse direction. -/
private theorem labels_joined {x y : FreeGroupoid D} (f : x ⟶ y) :
    ∀ r : imageOf d ⟶ x, Joined (labeledVertex d r) (labeledVertex d (r ≫ f)) := by
  induction f using FreeGroupoid.hom_rec with
  | homMk f =>
    intro r
    let a : labeledObject d r ⟶ labeledObject d (r ≫ FreeGroupoid.homMk f) := ⟨f, rfl⟩
    exact ⟨classifyingEdge a⟩
  | inv f ih =>
    intro r
    have h := (ih (r ≫ inv f)).symm
    rwa [Category.assoc, IsIso.inv_hom_id, Category.comp_id] at h
  | comp f g hf hg =>
    intro r
    simpa only [Category.assoc] using (hf r).trans (hg (r ≫ f))

private theorem liftedVertices_joined (x : Lifted d) :
    Joined (labeledVertex d (𝟙 (imageOf d))) (classifyingVertex x) := by
  cases x with
  | mk r =>
    rename_i x
    change Joined (labeledVertex d (𝟙 (imageOf d))) (labeledVertex d (x := imageOf x) r)
    simpa only [Category.id_comp] using
      labels_joined d (y := imageOf x) r (𝟙 (imageOf d))

private theorem joined_first_vertex {n : SimplexCategory} (c : (nerve (Lifted d)).obj (op n))
    (t : SimplexCategory.toTop.{u}.obj n) :
    Joined (classifyingVertex c.left) (simplexMap c t) := by
  let a := SimplexCategory.const ⦋0⦌ n 0
  have h := ConcreteCategory.congr_hom (simplexOperators a c) (default :
    SimplexCategory.toTop.{u}.obj ⦋0⦌)
  have e : simplexMap ((nerve (Lifted d)).map a.op c)
      (default : SimplexCategory.toTop.{u}.obj ⦋0⦌) = classifyingVertex c.left := by
    change realization.map (SSet.yonedaEquiv.symm ((nerve (Lifted d)).map a.op c))
      ((SSet.toTopSimplex.inv.app ⦋0⦌) default) = _
    have hc : (nerve (Lifted d)).map a.op c = ComposableArrows.mk₀ c.left :=
      ComposableArrows.ext₀ rfl
    rw [hc]
    exact congrArg (realization.map ((SSet.yonedaEquiv (X := nerve (Lifted d)) (n := ⦋0⦌)).symm
      (ComposableArrows.mk₀ c.left)))
      (Subsingleton.elim _ _)
  have hj := (PathConnectedSpace.joined ((SimplexCategory.toTop.map a) default) t).map
    (simplexMap c).hom.continuous
  change simplexMap c (SimplexCategory.toTop.map a default) =
    simplexMap ((nerve (Lifted d)).map a.op c) default at h
  rwa [h, e] at hj

private theorem liftedSpace_pathConnected : PathConnectedSpace (liftedSpace d) := by
  let a := labeledVertex d (𝟙 (imageOf d))
  have h (z : liftedSpace d) : Joined a z := by
    obtain ⟨n, c, t, rfl⟩ := exists_simplexMap_eq (nerve (Lifted d)) z
    exact (liftedVertices_joined d c.left).trans (joined_first_vertex d c t)
  exact ⟨⟨a⟩, fun x y ↦ (h x).symm.trans (h y)⟩

private theorem deck_subsingleton [ContractibleSpace (realization.obj (nerve D))] :
    Subsingleton (Deck d) := by
  let := liftedSpace_pathConnected d
  let h := coveringMap_isQuotientCoveringMap d
  let z := labeledVertex d (𝟙 (imageOf d))
  let e : coveringMap d ⁻¹' {coveringMap d z} := ⟨z, rfl⟩
  have hs := h.fundamentalGroupToMulOpposite_surjective e
  exact ⟨fun g k ↦ by
    obtain ⟨a, ha⟩ := hs (MulOpposite.op g)
    obtain ⟨b, hb⟩ := hs (MulOpposite.op k)
    exact MulOpposite.op_injective (ha.symm.trans ((congrArg _ (Subsingleton.elim a b)).trans hb))⟩

end Cover

theorem freeGroupoidUnique : NerveMonodromySpec.freeGroupoidUnique.{u} := by
  intro D _ hc x y
  let := hc
  obtain ⟨d, rfl⟩ := FreeGroupoid.of_obj_bijective.2 x
  obtain ⟨f⟩ := freeGroupoid_hom_nonempty (imageOf d) y
  let := deck_subsingleton d
  refine ⟨{ default := f, uniq := fun g ↦ ?_ }⟩
  have e : (Aut.of (asIso (g ≫ inv f)) : Deck d) = 1 := Subsingleton.elim _ _
  have h := congrArg (fun a : Deck d ↦ a.asIso.hom ≫ f) e
  change (g ≫ inv f) ≫ f = 𝟙 (imageOf d) ≫ f at h
  rwa [Category.assoc, IsIso.inv_hom_id, Category.comp_id, Category.id_comp] at h

end KTheoryFoundations.NerveMonodromy
