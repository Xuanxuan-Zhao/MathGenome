import MathGenome.Internal.TopologyRiemannianGeometry.P202.Duality.LocalOrientation
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Common.DiskProduct
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Common.EZ
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Common.Homology
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Products.ShuffleModel

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 800000
open CategoryTheory HomologicalComplex
open scoped TensorProduct
open P202Specs.SingularChains P202Specs.RelativeSingularChains
open P202Specs.AlexanderWhitney P202Specs.ShuffleModel P202Specs.SpheresDisks
open P202Specs.LocalOrientation
namespace JointTopology.DiskProduct
open DiskSpec
universe u v

theorem interval : interval_type.{u} := by
  intro R _
  have e (i : Fin 2) : face (n := 0) i edge =
      vertex (X := (cube 1).space) (fun _ => if i = 0 then 1 else 0) := by
    apply (simplexEquiv _ 0).injective
    rw [P202.SingularChains.simplexEquiv_face]
    ext z
    have hz : z = Convexity.StdSimplex.single 0 := Subsingleton.elim _ _
    rw [hz]
    simp only [edge, DiskSpec.vertex, Equiv.apply_symm_apply, ContinuousMap.comp_apply,
      P202.SingularChains.faceInclusion_vertex, ContinuousMap.coe_mk, ContinuousMap.const_apply]
    fin_cases i
    · exact congrArg (fun t : unitInterval => fun _ : Fin 1 => t) Convexity.StdSimplex.homeomorphI_single_one
    · exact congrArg (fun t : unitInterval => fun _ : Fin 1 => t) Convexity.StdSimplex.homeomorphI_single_zero
  rw [P202.SingularChains.boundary_single, Fin.sum_univ_two, e, e]
  simp [endpoint, sub_eq_add_neg]

variable {R : Type u} [CommRing R] {S : Type v} [CommRing S] (φ : R →+* S)

private def coeff (A : Type) : (A →₀ R) →+ (A →₀ S) :=
  Finsupp.mapRange.addMonoidHom φ.toAddMonoidHom

@[simp] private lemma coeff_single {A : Type} (x : A) (r : R) :
    coeff φ A (Finsupp.single x r) = Finsupp.single x (φ r) := by
  change Finsupp.mapRange φ φ.map_zero _ = _
  simp

private lemma coeff_smul {A : Type} (a : A →₀ R) (r : R) :
    coeff φ A (r • a) = φ r • coeff φ A a := by
  ext i
  change φ ((r • a) i) = (φ r • Finsupp.mapRange φ φ.map_zero a) i
  simp

lemma change_push (P Q : Pair.{0}) (f : P ⟶ Q) (n : ℕ) (c : Chains R P.space n) :
    change R φ (push R f c) = push S f (change R φ c) := by
  change coeff φ _ (((chainMap R R f.map).f n).hom c) =
    ((chainMap S S f.map).f n).hom (coeff φ _ c)
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | single s r => simp only [P202.SingularChains.chainMap_single, coeff_single]

lemma change_cross (X Y : TopCat.{0}) (p q : ℕ) (a : Chains R X p) (b : Chains R Y q) :
    change R φ (cross R a b) = cross S (change R φ a) (change R φ b) := by
  change coeff φ _ (shuffleComponent R X Y p q (a ⊗ₜ[R] b)) =
    shuffleComponent S X Y p q (coeff φ _ a ⊗ₜ[S] coeff φ _ b)
  induction a using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add, TensorProduct.add_tmul, ha, hb]
  | single s r =>
    induction b using Finsupp.induction_linear with
    | zero => simp
    | add a b ha hb => simp only [map_add, TensorProduct.tmul_add, ha, hb]
    | single t k =>
      have formula : P202Specs.ShuffleModel.component_formula_type.{u,0} := P202.ShuffleModel.component_formula
      have formulaS : P202Specs.ShuffleModel.component_formula_type.{v,0} := P202.ShuffleModel.component_formula
      simp only [coeff_single, formula R X Y p q s t r k, formulaS S X Y p q s t (φ r) (φ k), coeff_smul, map_mul,
        map_sum, map_zsmul, map_one]

theorem coefficients : coefficients_type.{u,v} := by
  intro R _ S _ φ
  refine ⟨?_, change_push φ, change_cross φ⟩
  intro n
  induction n with
  | zero => simp [boxChain, change]
  | succ n ih =>
    rw [boxChain, change_push, change_cross, ih, boxChain]
    simp [change]

section Normalize
variable {V W : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] (e : V ≃L[ℝ] W)

private def rescale (x : V) : W := (‖x‖ / ‖e x‖) • e x

private lemma rescale_norm (x : V) : ‖rescale e x‖ = ‖x‖ := by
  by_cases h : x = 0
  · simp [rescale,h]
  have hn : ‖e x‖ ≠ 0 := norm_ne_zero_iff.mpr (by simpa)
  rw [rescale, norm_smul, Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ hn]

private lemma rescale_inv (x : V) : rescale e.symm (rescale e x) = x := by
  by_cases h : x = 0
  · simp [rescale,h]
  have hx := norm_pos_iff.mpr h
  have he : 0 < ‖e x‖ := norm_pos_iff.mpr (by simpa)
  unfold rescale at *
  rw [map_smul, e.symm_apply_apply, norm_smul, norm_smul,
    Real.norm_of_nonneg (by positivity), smul_smul]
  convert one_smul ℝ x using 2
  field_simp

private lemma continuous_rescale : Continuous (rescale e) := by
  refine continuous_iff_continuousAt.mpr fun x => ?_
  by_cases h : x = 0
  · subst x
    rw [Metric.continuousAt_iff]
    intro ε hε
    refine ⟨ε,hε,fun y hy => ?_⟩
    rw [show rescale e 0 = 0 by simp [rescale], dist_zero_right, rescale_norm]
    simpa using hy
  · have hn : ‖e x‖ ≠ 0 := norm_ne_zero_iff.mpr (by simpa)
    exact (continuous_norm.continuousAt.div e.continuous.norm.continuousAt hn).smul
      e.continuous.continuousAt

end Normalize

variable {n : ℕ}
private def center (x : Cube n) : Fin n → ℝ := fun i => 2 * (x i : ℝ) - 1

private lemma center_le (x : Cube n) : ‖center x‖ ≤ 1 := by
  rw [pi_norm_le_iff_of_nonneg (by norm_num)]
  intro i
  rw [Real.norm_eq_abs, abs_le]
  unfold center
  constructor <;> linarith [(x i).property.1, (x i).property.2]

private lemma center_boundary (x : Cube n) :
    ‖center x‖ = 1 ↔ x ∈ (cube n).subspace := by
  change _ ↔ ∃ i, x i = 0 ∨ x i = 1
  have aux : ‖center x‖ = 1 ↔ ¬ ‖center x‖ < 1 :=
    ⟨fun h => by simp [h], fun h => le_antisymm (center_le x) (le_of_not_gt h)⟩
  rw [aux, pi_norm_lt_iff (by norm_num), not_forall]
  apply exists_congr
  intro i
  rw [Real.norm_eq_abs, abs_lt]
  simp only [center, ← Subtype.val_inj]
  change _ ↔ (x i : ℝ) = 0 ∨ (x i : ℝ) = 1
  constructor
  · intro h
    by_cases h0 : (x i : ℝ) = 0
    · exact Or.inl h0
    right
    by_contra h1
    exact h ⟨by linarith [lt_of_le_of_ne (x i).property.1 (Ne.symm h0)], by linarith [lt_of_le_of_ne (x i).property.2 h1]⟩
  · rintro (h|h) <;> rw [h] <;> norm_num

private def eucl (n : ℕ) : (Fin n → ℝ) ≃L[ℝ] E n :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n => ℝ)).symm

private def roundCube (x : Cube n) : P202.Cellular.Disk n :=
  ⟨rescale (eucl n) (center x), by
    rw [Metric.mem_closedBall, dist_zero_right, rescale_norm]
    exact center_le x⟩

private lemma round_bijective : Function.Bijective (roundCube (n := n)) := by
  constructor
  · intro x y h
    have h' := congrArg (fun z : P202.Cellular.Disk n => rescale (eucl n).symm z.val) h
    change rescale (eucl n).symm (rescale (eucl n) (center x)) =
      rescale (eucl n).symm (rescale (eucl n) (center y)) at h'
    rw [rescale_inv, rescale_inv] at h'
    funext i
    apply Subtype.ext
    have hi := congrFun h' i
    unfold center at hi
    linarith
  · intro y
    let z := rescale (eucl n).symm y.val
    have hz : ‖z‖ ≤ 1 := by
      rw [show ‖z‖ = ‖y.val‖ from rescale_norm _ _]
      simpa only [Metric.mem_closedBall, dist_zero_right] using y.property
    let x : Cube n := fun i => ⟨(z i + 1)/2, by
      have hi := (pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 1)).mp hz i
      rw [Real.norm_eq_abs, abs_le] at hi
      constructor <;> linarith⟩
    refine ⟨x, Subtype.ext ?_⟩
    have he : center x = z := by funext i; dsimp [center,x]; ring
    change rescale (eucl n) (center x) = y.val
    rw [he]
    exact rescale_inv (eucl n).symm _

theorem radial : radial_type := by
  intro n
  let e : Cube n ≃ₜ P202.Cellular.Disk n :=
    Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective roundCube round_bijective)
      (((continuous_rescale (eucl n)).comp (show Continuous (center (n := n)) by
        unfold center; fun_prop)).subtype_mk _)
  have he (x : Cube n) : e x ∈ (diskPair n).subspace ↔ x ∈ (cube n).subspace := by
    change ‖rescale (eucl n) (center x)‖ = 1 ↔ _
    rw [rescale_norm, center_boundary]
  let f : cube n ⟶ diskPair n := ⟨TopCat.ofHom ⟨e,e.continuous⟩, fun x => (he x).mpr⟩
  let g : diskPair n ⟶ cube n := ⟨TopCat.ofHom ⟨e.symm,e.symm.continuous⟩,
    fun y hy => (he (e.symm y)).mp (by rw [e.apply_symm_apply]; exact hy)⟩
  refine ⟨f, ⟨⟨g, ?_, ?_⟩⟩, ?_⟩
  · apply PairMap.ext
    ext x
    exact e.symm_apply_apply x
  · apply PairMap.ext
    ext x
    exact e.apply_symm_apply x
  · intro x
    change ∃ t : ℝ, 0 < t ∧ ∀ i, rescale (eucl n) (center x) i = t * center x i
    by_cases hx : center x = 0
    · exact ⟨1,one_pos,by simp [hx,rescale]⟩
    exact ⟨‖center x‖ / ‖eucl n (center x)‖,
      div_pos (norm_pos_iff.mpr hx) (norm_pos_iff.mpr (by simpa)), fun _ => rfl⟩

section Support
variable (R : Type u) [CommRing R]
private abbrev act {X Y : TopCat.{0}} (f : X ⟶ Y) (m : ℕ) : Chains R X m →ₗ[R] Chains R Y m :=
  ((chainMap R R f).f m).hom

private def supported (P : Pair.{0}) {m : ℕ} (a : Chains R P.space m) : Prop :=
  a ∈ (act R P.inclusion m).range

private lemma support_map {X : TopCat.{0}} (P : Pair.{0}) (f : X ⟶ P.space)
    (hf : ∀ x, f x ∈ P.subspace) {m : ℕ} (a : Chains R X m) :
    supported R P (act R f m a) := by
  let g : X ⟶ P.sub := TopCat.ofHom ⟨fun x => ⟨f x,hf x⟩, f.hom.continuous.subtype_mk _⟩
  refine ⟨act R g m a, ?_⟩
  have h : chainMap R R f = chainMap R R g ≫ chainMap R R P.inclusion :=
    (chainFunctor R R).map_comp g P.inclusion
  unfold act
  rw [h]
  rfl

private lemma support_push {P Q : Pair.{0}} (f : P ⟶ Q) {m : ℕ} {a : Chains R P.space m}
    (ha : supported R P a) : supported R Q (act R f.map m a) := by
  rcases ha with ⟨c,rfl⟩
  have h := support_map R Q (P.inclusion ≫ f.map) (fun x => f.mapsTo x.property) c
  unfold act chainMap at h
  rw [Functor.map_comp] at h
  exact h

private lemma cross_act {X Y Z W : TopCat.{0}} (f : X ⟶ Z) (g : Y ⟶ W)
    {p q : ℕ} (a : Chains R X p) (b : Chains R Y q) :
    act R (productMap f g) (p+q) (cross R a b) =
      cross R (act R f p a) (act R g q b) := by
  have h := LinearMap.congr_fun (P202.ShuffleModel.component_natural R f g p q) (a ⊗ₜ[R] b)
  simp only [LinearMap.comp_apply] at h
  exact h

private lemma act_id {X : TopCat.{0}} {p : ℕ} (a : Chains R X p) : act R (𝟙 X) p a = a := by
  unfold act chainMap
  rw [(chainFunctor R R).map_id]
  rfl

private lemma support_side (n : ℕ) {p q : ℕ} {a : Chains R (cube n).space p}
    (ha : supported R (cube n) a) (b : Chains R (cube 1).space q) :
    supported R (side n) (cross R a b) := by
  rcases ha with ⟨c,rfl⟩
  have h := support_map R (side n) (productMap (cube n).inclusion (𝟙 (cube 1).space))
    (fun x => x.1.property) (cross R c b)
  have eq := cross_act R (cube n).inclusion (𝟙 (cube 1).space) c b
  rw [act_id] at eq
  exact (congrArg (fun z => supported R (side n) (m := p+q) z) eq).mp h

private lemma support_endpoint (t : unitInterval) (ht : t = 0 ∨ t = 1) :
    supported R (cube 1) (endpoint R t) := by
  let y : (cube 1).sub := ⟨fun _ => t, 0, ht⟩
  refine ⟨Finsupp.single (DiskSpec.vertex (X := (cube 1).sub) y) 1, ?_⟩
  exact P202.SingularChains.chainMap_single R R (cube 1).inclusion 0 (DiskSpec.vertex (X := (cube 1).sub) y) 1

private def caps (n : ℕ) : Chains R (side n).space n :=
  cross R (boxChain R n) (endpoint R 1 - endpoint R 0)

private lemma support_caps (n : ℕ) :
    supported R (prodPair (cube n) (cube 1)) (caps R n) := by
  have hc : supported R (cube 1) (endpoint R 1 - endpoint R 0) :=
    Submodule.sub_mem _ (support_endpoint R 1 (.inr rfl)) (support_endpoint R 0 (.inl rfl))
  rcases hc with ⟨c,hc⟩
  have h := support_map R (prodPair (cube n) (cube 1))
    (productMap (𝟙 (cube n).space) (cube 1).inclusion)
    (fun x => Or.inr x.2.property) (cross R (boxChain R n) c)
  have eq := cross_act R (𝟙 (cube n).space) (cube 1).inclusion (boxChain R n) c
  rw [act_id, hc] at eq
  exact (congrArg (fun z => supported R (prodPair (cube n) (cube 1)) (m := n+0) z) eq).mp h

private def lateral (n : ℕ) : Chains R (side n).space n :=
  let d : Chains R (side n).space n := boundary R R (side n).space n (cross R (boxChain R n) (Finsupp.single edge 1))
  d -
    (-1 : ℤ)^n • caps R n

private lemma box_support (n : ℕ) (ih : supported R (side n) (lateral R n)) :
    supported R (cube (n+1)) (boundary R R (cube (n+1)).space n (boxChain R (n+1))) := by
    have hi : supported R (prodPair (cube n) (cube 1)) (lateral R n) :=
      support_push R (P := side n) (Q := prodPair (cube n) (cube 1))
        ⟨𝟙 _,fun _ h => Or.inl h⟩ ih |>.imp (fun _ h => h.trans (act_id R _))
    have hb : supported R (prodPair (cube n) (cube 1))
        (boundary R R (side n).space n (cross R (boxChain R n) (Finsupp.single edge 1))) := by
      have hs : supported R (prodPair (cube n) (cube 1)) ((-1 : ℤ)^n • caps R n) := by
        obtain ⟨z,hz⟩ := support_caps R n
        exact ⟨(-1 : ℤ)^n • z, by rw [map_zsmul,hz]⟩
      have h := Submodule.add_mem _ hi hs
      unfold lateral at h
      dsimp only at h
      rwa [sub_add_cancel] at h
    have h := support_push R (joinCube n 1) hb
    have he := (chainMap R R (joinCube n 1).map).comm (n+1) n
    rw [boxChain, push]
    exact (congrArg (fun f => supported R (cube (n+1))
        (ModuleCat.Hom.hom f (cross R (boxChain R n) (Finsupp.single edge 1)))) he).mpr h

private lemma lateral_support (n : ℕ) : supported R (side n) (lateral R n) := by
  induction n with
  | zero =>
    have h := P202.EilenbergZilber.boundary_shuffle_zero_left R (cube 0).space
      (cube 1).space 0 (boxChain R 0) (Finsupp.single edge 1)
    rw [interval R] at h
    have he : lateral R 0 = 0 := by
      unfold lateral
      dsimp only
      rw [pow_zero, one_smul, sub_eq_zero]
      exact h
    rw [he]
    exact Submodule.zero_mem _
  | succ n ih =>
    have hc := box_support R n ih
    have h := P202.EilenbergZilber.boundary_shuffle_positive R (cube (n+1)).space
      (cube 1).space n 0 (boxChain R (n+1)) (Finsupp.single edge 1)
    rw [interval R] at h
    have he : lateral R (n+1) = cross R (boundary R R (cube (n+1)).space n
        (boxChain R (n+1))) (Finsupp.single edge 1) := by
      unfold lateral
      dsimp only
      rw [sub_eq_iff_eq_add]
      exact h
    rw [he]
    exact support_side R _ hc _

open CategoryTheory.Limits
private lemma rel_supported (P : Pair.{0}) {m : ℕ} {a : Chains R P.space m}
    (h : supported R P a) : rel R P a = 0 := by
  obtain ⟨z,rfl⟩ := h
  have hh : (inclusion (chainFunctor R R) P).f m ≫
      (ordinaryNonnegativeIso R R P.space m).inv ≫
      (projection (ordinaryFunctor R R) P).f (m : ℤ) = 0 := by
    rw [← cancel_epi (ordinaryNonnegativeIso R R P.sub m).hom,
      ← Category.assoc, ← ordinary_inclusion_degree, Category.assoc,
      Iso.hom_inv_id_assoc, ← HomologicalComplex.comp_f, cokernel.condition]
    simp
  exact DFunLike.congr_fun (congrArg ModuleCat.Hom.hom hh) z

end Support

theorem suspension : suspension_type.{u} := by
  intro R _ n
  have h := rel_supported R (side n) (lateral_support R n)
  unfold lateral rel at h
  simp only [map_sub, map_zsmul, sub_eq_zero] at h
  exact h

section Puncture
private abbrev D (n : ℕ) := P202.Cellular.Disk n
private abbrev B (n : ℕ) := {x : D n // ‖x.val‖ = 1}
private abbrev U (n : ℕ) := {x : E n // x ≠ 0}

private def normalizePoint (y : U n) : B n :=
  let z := ‖y.val‖⁻¹ • y.val
  have hz : ‖z‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr y.property)]
  ⟨⟨z, by rw [Metric.mem_closedBall, dist_zero_right, hz]⟩, hz⟩

private lemma normalize_cont : Continuous (normalizePoint (n := n)) := by
  exact (((continuous_subtype_val.norm.inv₀ (fun y : U n =>
    norm_ne_zero_iff.mpr y.property)).smul continuous_subtype_val).subtype_mk _).subtype_mk _

private def normalizeMap (n : ℕ) : (punctured n).sub ⟶ (diskPair n).sub :=
  TopCat.ofHom ⟨normalizePoint,normalize_cont⟩

private lemma norm_retract (n : ℕ) :
    (intoLocal n).restrict ≫ normalizeMap n = 𝟙 _ := by
  ext x
  apply Subtype.ext
  change ‖x.val.val‖⁻¹ • x.val.val = x.val.val
  rw [show ‖x.val.val‖ = 1 from x.property, inv_one, one_smul]

private def stretch (z : unitInterval × U n) : ℝ :=
  (1 - (z.1 : ℝ)) * ‖z.2.val‖⁻¹ + (z.1 : ℝ)

private lemma stretch_pos (z : unitInterval × U n) : 0 < stretch z := by
  have h := inv_pos.mpr (norm_pos_iff.mpr z.2.property)
  unfold stretch
  rcases (z.1.property.2).eq_or_lt with ht|ht
  · rw [ht]; norm_num
  exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr ht) h) z.1.property.1

private def stretchHomotopy (n : ℕ) :
    TopCat.Homotopy (normalizeMap n ≫ (intoLocal n).restrict) (𝟙 _) where
  toFun := fun z : unitInterval × U n =>
    ⟨stretch z • z.2.val, smul_ne_zero (stretch_pos z).ne' z.2.property⟩
  continuous_toFun := by
    have h : Continuous (stretch (n := n)) := by
      unfold stretch
      fun_prop (disch := exact fun z => norm_ne_zero_iff.mpr z.2.property)
    exact (h.smul (continuous_subtype_val.comp continuous_snd)).subtype_mk _
  map_zero_left := by
    intro x
    apply Subtype.ext
    change U n at x
    change ((1 - (0 : ℝ)) * ‖x.val‖⁻¹ + 0) • x.val = ‖x.val‖⁻¹ • x.val
    simp
  map_one_left := by
    intro x
    apply Subtype.ext
    change U n at x
    change ((1 - (1 : ℝ)) * ‖x.val‖⁻¹ + 1) • x.val = x.val
    simp

private def shrink (n : ℕ) : (punctured n).space ⟶ (diskPair n).space :=
  TopCat.ofHom (ContinuousMap.const (E n) (⟨0,by simp⟩ : D n))

private def contractDisk (n : ℕ) :
    TopCat.Homotopy ((intoLocal n).map ≫ shrink n) (𝟙 _) where
  toFun := fun z : unitInterval × D n => ⟨(z.1 : ℝ) • z.2.val, by
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg z.1.property.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) z.1.property.2).trans (by
      simpa only [Metric.mem_closedBall,dist_zero_right] using z.2.property)⟩
  continuous_toFun := ((continuous_subtype_val.comp continuous_fst).smul
    (continuous_subtype_val.comp continuous_snd)).subtype_mk _
  map_zero_left := by intro x; apply Subtype.ext; exact zero_smul ℝ x.val
  map_one_left := by intro x; apply Subtype.ext; exact one_smul ℝ x.val

private def contractAmbient (n : ℕ) :
    TopCat.Homotopy (shrink n ≫ (intoLocal n).map) (𝟙 _) where
  toFun := fun z : unitInterval × E n => (z.1 : ℝ) • z.2
  continuous_toFun := by
    change Continuous (fun z : unitInterval × E n => (z.1 : ℝ) • z.2)
    fun_prop
  map_zero_left := by intro x; change E n at x; exact zero_smul ℝ x
  map_one_left := by intro x; change E n at x; exact one_smul ℝ x

theorem diskToLocal (R : Type u) [CommRing R] (n : ℕ) :
    QuasiIso (relativeMap (ordinaryFunctor R R) (intoLocal n)) := by
  rw [quasiIso_iff]
  intro j
  rw [quasiIsoAt_iff_isIso_homologyMap]
  apply P202.LocalOrientation.relative_isIso_of_homology_isIso R R (intoLocal n)
  · intro k
    have h : TopCat.Homotopy ((intoLocal n).restrict ≫ normalizeMap n) (𝟙 _) := by
      rw [norm_retract]
      exact ContinuousMap.Homotopy.refl _
    exact (P202.PrismHomotopy.homologyIso R R _ _ h (stretchHomotopy n) k).1
  · intro k
    exact (P202.PrismHomotopy.homologyIso R R _ _ (contractDisk n) (contractAmbient n) k).1

end Puncture

section Classes
variable (R : Type u) [CommRing R]

lemma rel_boundary (P : Pair.{0}) (m : ℕ) (a : Chains R P.space (m+1)) :
    (ordinary R R P).d (m+1 : ℕ) m (rel R P a) =
      rel R P (boundary R R P.space m a) := by
  have h : (ordinaryNonnegativeIso R R P.space (m+1)).inv ≫
      (projection (ordinaryFunctor R R) P).f (m+1 : ℕ) ≫
      (ordinary R R P).d (m+1 : ℕ) m =
      (complex R R P.space).d (m+1) m ≫ (ordinaryNonnegativeIso R R P.space m).inv ≫
      (projection (ordinaryFunctor R R) P).f m := by
    rw [(projection (ordinaryFunctor R R) P).comm,
      ← P202.SingularChains.ordinary_boundary]
    simp only [Category.assoc, Iso.hom_inv_id_assoc]
    rfl
  exact DFunLike.congr_fun (congrArg ModuleCat.Hom.hom h) a

theorem boxCycle (m : ℕ) : (ordinary R R (cube m)).d m ((m : ℤ)-1)
    (rel R (cube m) (boxChain R m)) = 0 := by
  cases m with
  | zero =>
    have h := (projection (ordinaryFunctor R R) (cube 0)).comm 0 (-1)
    erw [P202.SingularChains.ordinary_boundary_zero R R (cube 0).space (-1), Limits.zero_comp] at h
    exact DFunLike.congr_fun (congrArg ModuleCat.Hom.hom h)
      ((ordinaryNonnegativeIso R R (cube 0).space 0).inv (boxChain R 0))
  | succ m =>
    rw [show ((m+1 : ℕ) : ℤ)-1 = (m : ℤ) by omega, rel_boundary]
    exact rel_supported R _ (box_support R m (lateral_support R m))

lemma rel_push {P Q : Pair.{0}} (f : P ⟶ Q) {m : ℕ} (a : Chains R P.space m) :
    (relativeMap (ordinaryFunctor R R) f).f (m : ℤ) (rel R P a) =
      rel R Q (push R f a) := by
  have h : (ordinaryNonnegativeIso R R P.space m).inv ≫
      (projection (ordinaryFunctor R R) P).f m ≫ (relativeMap (ordinaryFunctor R R) f).f m =
      (chainMap R R f.map).f m ≫ (ordinaryNonnegativeIso R R Q.space m).inv ≫
      (projection (ordinaryFunctor R R) Q).f m := by
    rw [← HomologicalComplex.comp_f, projection_map, HomologicalComplex.comp_f]
    change _ ≫ (extendMap (chainMap R R f.map) (degreeEmbedding 0)).f _ ≫ _ = _
    rw [extendMap_f _ _ (show (degreeEmbedding 0).f m = (m : ℤ) by
      change (0 : ℤ) + m = m; omega)]
    simp [ordinaryNonnegativeIso]
  exact DFunLike.congr_fun (congrArg ModuleCat.Hom.hom h) a

lemma fundamental_push {P Q : Pair.{0}} (f : P ⟶ Q)
    (hf : QuasiIso (relativeMap (ordinaryFunctor R R) f)) {m : ℕ} {a : Chains R P.space m}
    (ha : Fundamental R P a) : Fundamental R Q (push R f a) := by
  obtain ⟨_,⟨hz,rfl⟩,hg⟩ := ha
  let F := relativeMap (ordinaryFunctor R R) f
  have h : (ordinary R R Q).d m ((m : ℤ)-1) (F.f m (rel R P a)) = 0 := by
    rw [← ModuleCat.comp_apply, F.comm, ModuleCat.comp_apply, hz, map_zero]
  let e := (asIso (homologyMap F (m : ℤ))).toLinearEquiv
  refine ⟨e (classOf R _ _ _ hz), ?_, ?_⟩
  · unfold Represents
    rw [← rel_push]
    exact ⟨h,(P202.MayerVietoris.classOf_map.{u,0} F _ _ hz h).symm⟩
  · unfold IsGenerator
    simpa only [Function.comp_def, map_smul] using e.bijective.comp hg

end Classes

private lemma isoQuasi (R : Type u) [CommRing R] {P Q : Pair.{0}} (f : P ⟶ Q)
    [IsIso f] : QuasiIso (relativeMap (ordinaryFunctor R R) f) := by
  change QuasiIso ((relativeFunctor (ordinaryFunctor R R)).map f)
  infer_instance

private def pointIso : simplexPair 0 ≅ cube 0 where
  hom := ⟨TopCat.ofHom (ContinuousMap.const _ (fun _ : Fin 0 => (0 : unitInterval))), by
    intro x h
    rcases h with ⟨i,hi⟩
    have hx : x = Convexity.StdSimplex.single 0 := Subsingleton.elim (α := Convexity.StdSimplex ℝ (Fin 1)) _ _
    have hi0 : i = 0 := by omega
    rw [hx,hi0] at hi
    simp at hi⟩
  inv := ⟨TopCat.ofHom (ContinuousMap.const _ (Convexity.StdSimplex.single (0 : Fin 1))), by
    rintro x ⟨i,_⟩
    exact Fin.elim0 i⟩
  hom_inv_id := by
    apply PairMap.ext
    ext x
    exact Subsingleton.elim (α := Convexity.StdSimplex ℝ (Fin 1)) _ _
  inv_hom_id := by
    apply PairMap.ext
    ext x
    exact Subsingleton.elim (α := Fin 0 → unitInterval) _ _

theorem pointGenerator (R : Type u) [CommRing R] :
    Fundamental R (cube 0) (boxChain R 0) := by
  obtain ⟨hz,e,he⟩ := P202.SpheresDisks.simplexGenerator R R 0
  have h : Fundamental R (simplexPair 0) (affineChain R 0 1) := by
    refine ⟨classOf R _ _ _ (hz 1), ⟨hz 1,rfl⟩, ?_⟩
    unfold IsGenerator
    apply (Function.Bijective.of_comp_iff' e.bijective _).mp
    simp only [Function.comp_def, map_smul, he, smul_eq_mul, mul_one]
    exact Function.bijective_id
  have eq : push R pointIso.hom (affineChain R 0 1) = boxChain R 0 := by
    exact P202.SingularChains.chainMap_single R R pointIso.hom.map 0 (affineSimplex 0) 1
  rw [← eq]
  exact fundamental_push R _ (isoQuasi R pointIso.hom) h

theorem comparison_of_box (R : Type u) [CommRing R] (n : ℕ)
    (hc : Fundamental R (cube n) (boxChain R n)) (f : cube n ⟶ diskPair n) (hf : Radial n f) :
    Fundamental R (diskPair n) (push R f (boxChain R n)) ∧
    Fundamental R (punctured n) (push R (f ≫ intoLocal n) (boxChain R n)) := by
  have := hf.1
  have hd := fundamental_push R f (isoQuasi R f) hc
  refine ⟨hd,?_⟩
  have h : chainMap R R (f ≫ intoLocal n).map =
      chainMap R R f.map ≫ chainMap R R (intoLocal n).map :=
    (chainFunctor R R).map_comp _ _
  unfold push
  rw [h]
  exact fundamental_push R _ (diskToLocal R n) hd

open P202Specs.PrismHomotopy
section Block
variable {p q : ℕ}

private def valueAt {P : Pair.{0}} (f : P ⟶ punctured n) (x : P.space) : E n := f.map x

private def interpolate {P : Pair.{0}} (f g : P ⟶ punctured n) :
    TopCat.Homotopy f.map g.map where
  toFun z := (1 - (z.1 : ℝ)) • (valueAt f z.2) + (z.1 : ℝ) • (valueAt g z.2)
  continuous_toFun := by
    have hf : Continuous (fun z : P.space => (valueAt f z)) := f.map.hom.continuous
    have hg : Continuous (fun z : P.space => (valueAt g z)) := g.map.hom.continuous
    change Continuous (fun z : unitInterval × P.space => (1 - (z.1 : ℝ)) • valueAt f z.2 + (z.1 : ℝ) • valueAt g z.2)
    exact ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
      (hf.comp continuous_snd)).add ((continuous_subtype_val.comp continuous_fst).smul
      (hg.comp continuous_snd))
  map_zero_left := by
    intro x
    change (1 - (0 : ℝ)) • (valueAt f x) + (0 : ℝ) • (valueAt g x) = _
    simp
    rfl
  map_one_left := by
    intro x
    change (1 - (1 : ℝ)) • (valueAt f x) + (1 : ℝ) • (valueAt g x) = _
    simp
    rfl

private lemma interpolate_nonzero {P : Pair.{0}} (f g : P ⟶ punctured n)
    (x : P.space) (t : unitInterval) (i : Fin n) (a b c : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hc : c ≠ 0) (h : (valueAt f x) i = a*c) (k : (valueAt g x) i = b*c) :
    interpolate f g (t,x) ∈ (punctured n).subspace := by
  intro he
  have hh := congrArg (fun z : E n => z i) he
  change (1-(t : ℝ)) * (valueAt f x) i + (t : ℝ) * (valueAt g x) i = 0 at hh
  rw [h,k,← mul_assoc,← mul_assoc,← add_mul] at hh
  have hpos : 0 < (1-(t : ℝ))*a + (t : ℝ)*b := by
    rcases t.property.2.eq_or_lt with ht|ht
    · simpa [ht]
    · exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr ht) ha)
        (mul_nonneg t.property.1 hb.le)
  exact mul_ne_zero hpos.ne' hc hh

private lemma end_ne {x : unitInterval} (hx : x = 0 ∨ x = 1) : 2 * (x : ℝ) - 1 ≠ 0 := by
  rcases hx with rfl|rfl <;> norm_num

def blockHomotopy {f : cube p ⟶ diskPair p} {g : cube q ⟶ diskPair q}
    {h : cube (p+q) ⟶ diskPair (p+q)} (hf : Radial p f) (hg : Radial q g)
    (hh : Radial (p+q) h) :
    PairHomotopy (prodMap f g ≫ prodMap (intoLocal p) (intoLocal q) ≫ joinLocal p q)
      (joinCube p q ≫ h ≫ intoLocal (p+q)) where
  homotopy := interpolate _ _
  preserves := by
    intro t z
    let x : Cube p := z.val.1
    let y : Cube q := z.val.2
    obtain ⟨b,hb,hb'⟩ := hh.2 (Fin.append x y)
    rcases z.property with ⟨i,hi⟩ | ⟨i,hi⟩
    · obtain ⟨a,ha,ha'⟩ := hf.2 x
      refine interpolate_nonzero _ _ _ _ (Fin.castAdd q i) a b _ ha hb
        (end_ne (x := x i) hi) ?_ ?_
      · change Fin.append (⇑(f.map x).val) (⇑(g.map y).val) (Fin.castAdd q i) = _
        rw [Fin.append_left, ha']
      · have eq := hb' (Fin.castAdd q i)
        rw [Fin.append_left] at eq
        exact eq
    · obtain ⟨a,ha,ha'⟩ := hg.2 y
      refine interpolate_nonzero _ _ _ _ (Fin.natAdd p i) a b _ ha hb
        (end_ne (x := y i) hi) ?_ ?_
      · change Fin.append (⇑(f.map x).val) (⇑(g.map y).val) (Fin.natAdd p i) = _
        rw [Fin.append_right, ha']
      · have eq := hb' (Fin.natAdd p i)
        rw [Fin.append_right] at eq
        exact eq

end Block

section Transport
variable (R : Type u) [CommRing R] {P Q T : Pair.{0}} {m : ℕ}

lemma represents_push (f : P ⟶ Q) {a : Chains R P.space m}
    {x : relativeHomology R R P (m : ℤ)} (ha : Represents R P a x) :
    Represents R Q (push R f a) ((relativeHomologyFunctor R R m).map f x) := by
  obtain ⟨hz,rfl⟩ := ha
  let F := relativeMap (ordinaryFunctor R R) f
  have h : (ordinary R R Q).d m ((m : ℤ)-1) (F.f m (rel R P a)) = 0 := by
    rw [← ModuleCat.comp_apply, F.comm, ModuleCat.comp_apply, hz, map_zero]
  unfold Represents
  rw [← rel_push]
  exact ⟨h,(P202.MayerVietoris.classOf_map.{u,0} F _ _ hz h).symm⟩

lemma push_comp (f : P ⟶ Q) (g : Q ⟶ T) (a : Chains R P.space m) :
    push R (f ≫ g) a = push R g (push R f a) := by
  have h : chainMap R R (f ≫ g).map = chainMap R R f.map ≫ chainMap R R g.map :=
    (chainFunctor R R).map_comp _ _
  unfold push
  rw [h]
  rfl

def splitCube (p q : ℕ) : cube (p+q) ⟶ prodPair (cube p) (cube q) where
  map := TopCat.ofHom ⟨fun x : Cube (p+q) =>
    ((fun i => x (Fin.castAdd q i)), (fun j => x (Fin.natAdd p j))), by fun_prop⟩
  mapsTo := by
    rintro x ⟨i,hi⟩
    revert hi
    refine Fin.addCases (fun j h => Or.inl ⟨j,h⟩) (fun j h => Or.inr ⟨j,h⟩) i

theorem join_split (p q : ℕ) : joinCube p q ≫ splitCube p q = 𝟙 _ := by
  apply PairMap.ext
  ext z
  apply Prod.ext
  · funext i
    exact Fin.append_left z.1 z.2 i
  · funext i
    exact Fin.append_right z.1 z.2 i

theorem split_join (p q : ℕ) : splitCube p q ≫ joinCube p q = 𝟙 _ := by
  apply PairMap.ext
  ext z
  exact Fin.append_castAdd_natAdd (f := (z : Cube (p+q)))

instance (p q : ℕ) : IsIso (joinCube p q) :=
  ⟨⟨splitCube p q,join_split p q,split_join p q⟩⟩

instance (p q : ℕ) : IsIso (splitCube p q) :=
  ⟨⟨joinCube p q,split_join p q,join_split p q⟩⟩

lemma split_push_join {p q : ℕ} (a : Chains R (prodPair (cube p) (cube q)).space m) :
    push R (splitCube p q) (push R (joinCube p q) a) = a := by
  rw [← push_comp, join_split]
  exact act_id R _

lemma fundamental_of_same {a b : Chains R P.space m} (h : Same R P a b)
    (hb : Fundamental R P b) : Fundamental R P a := by
  obtain ⟨x,hx,⟨hz,rfl⟩⟩ := h
  obtain ⟨y,⟨_,rfl⟩,hy⟩ := hb
  exact ⟨_,hx,hy⟩

lemma product_of_cube {p q : ℕ} (a : Chains R (prodPair (cube p) (cube q)).space (p+q))
    (h : Same R (cube (p+q)) (push R (joinCube p q) a) (boxChain R (p+q)))
    (hb : Fundamental R (cube (p+q)) (boxChain R (p+q))) :
    Fundamental R (prodPair (cube p) (cube q)) a := by
  have hp := fundamental_push R (splitCube p q) (isoQuasi R _) (fundamental_of_same R h hb)
  rwa [split_push_join] at hp

theorem orderedLocal_of_cube {p q : ℕ} {f : cube p ⟶ diskPair p} {g : cube q ⟶ diskPair q}
    {h : cube (p+q) ⟶ diskPair (p+q)} (hf : Radial p f) (hg : Radial q g)
    (hh : Radial (p+q) h)
    (hc : Same R (cube (p+q))
      (push R (joinCube p q) (cross R (boxChain R p) (boxChain R q))) (boxChain R (p+q)))
    :
    Same R (punctured (p+q))
      (push R (prodMap (intoLocal p) (intoLocal q) ≫ joinLocal p q)
        (cross R (push R f (boxChain R p)) (push R g (boxChain R q))))
      (push R (h ≫ intoLocal (p+q)) (boxChain R (p+q))) := by
  obtain ⟨y,hy,hy'⟩ := hc
  let x := (relativeHomologyFunctor R R (p+q : ℕ)).map (splitCube p q) y
  have hx := represents_push R (splitCube p q) hy
  rw [split_push_join] at hx
  have eq : (relativeHomologyFunctor R R (p+q : ℕ)).map (joinCube p q) x = y := by
    obtain ⟨_,rfl⟩ := hy
    exact (represents_push R (joinCube p q) hx).choose_spec.symm
  have ht := represents_push R (prodMap f g ≫ prodMap (intoLocal p) (intoLocal q) ≫
    joinLocal p q) hx
  have he : push R (prodMap f g) (cross R (boxChain R p) (boxChain R q)) =
      cross R (push R f (boxChain R p)) (push R g (boxChain R q)) :=
    cross_act R f.map g.map _ _
  rw [push_comp, he, (P202.PrismHomotopy.relativeHomology R R (blockHomotopy hf hg hh) _).1,
    Functor.map_comp, ModuleCat.comp_apply, eq] at ht
  exact ⟨_,ht,represents_push R _ hy'⟩

end Transport

section Product
variable {p q : ℕ}

def splitLocal (p q : ℕ) : punctured (p+q) ⟶ prodPair (punctured p) (punctured q) where
  map := TopCat.ofHom ⟨fun x : E (p+q) =>
    (WithLp.toLp 2 (fun i => x (Fin.castAdd q i)), WithLp.toLp 2 (fun j => x (Fin.natAdd p j))),
    by fun_prop⟩
  mapsTo := by
    intro x h
    change E (p+q) at x
    change WithLp.toLp 2 (fun i => x (Fin.castAdd q i)) ≠ (0 : E p) ∨
      WithLp.toLp 2 (fun j => x (Fin.natAdd p j)) ≠ (0 : E q)
    by_contra! he
    apply h
    ext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · exact congrArg (fun v : E p => v j) he.1
    · exact congrArg (fun v : E q => v j) he.2

lemma local_split_join (p q : ℕ) : splitLocal p q ≫ joinLocal p q = 𝟙 _ := by
  apply PairMap.ext
  ext x
  exact congrArg (WithLp.toLp 2) (Fin.append_castAdd_natAdd (f := (x : E (p+q)).ofLp))

instance (p q : ℕ) : IsIso (splitLocal p q) := by
  refine ⟨⟨joinLocal p q,local_split_join p q,?_⟩⟩
  apply PairMap.ext
  ext x
  apply Prod.ext
  · apply PiLp.ext
    intro i
    exact Fin.append_left (x.1 : E p).ofLp (x.2 : E q).ofLp i
  · apply PiLp.ext
    intro i
    exact Fin.append_right (x.1 : E p).ofLp (x.2 : E q).ofLp i

lemma prodMap_comp {A B C D' F G : Pair.{0}} (f : A ⟶ B) (g : C ⟶ D')
    (h : B ⟶ F) (k : D' ⟶ G) :
    prodMap f g ≫ prodMap h k = prodMap (f ≫ h) (g ≫ k) := rfl

instance {A B C D' : Pair.{0}} (f : A ⟶ B) (g : C ⟶ D') [IsIso f] [IsIso g] :
    IsIso (prodMap f g) := by
  refine ⟨⟨prodMap (inv f) (inv g), ?_, ?_⟩⟩ <;> rw [prodMap_comp] <;> simp <;> rfl

variable (R : Type u) [CommRing R]

lemma push_cross {A B C D' : Pair.{0}} (f : A ⟶ B) (g : C ⟶ D')
    (a : Chains R A.space p) (b : Chains R C.space q) :
    push R (prodMap f g) (cross R a b) = cross R (push R f a) (push R g b) :=
  cross_act R f.map g.map a b

theorem diskProduct_of_cube {f : cube p ⟶ diskPair p} {g : cube q ⟶ diskPair q}
    (hf : Radial p f) (hg : Radial q g)
    (hc : Fundamental R (prodPair (cube p) (cube q)) (cross R (boxChain R p) (boxChain R q))) :
    Fundamental R (prodPair (diskPair p) (diskPair q))
      (cross R (push R f (boxChain R p)) (push R g (boxChain R q))) := by
  have := hf.1
  have := hg.1
  rw [← push_cross]
  exact fundamental_push R _ (isoQuasi R _) hc

theorem localProduct_of_cube {f : cube p ⟶ diskPair p} {g : cube q ⟶ diskPair q}
    (hf : Radial p f) (hg : Radial q g)
    (hc : Same R (cube (p+q))
      (push R (joinCube p q) (cross R (boxChain R p) (boxChain R q))) (boxChain R (p+q)))
    (hb : Fundamental R (cube (p+q)) (boxChain R (p+q))) :
    Fundamental R (prodPair (punctured p) (punctured q))
      (cross R (push R (f ≫ intoLocal p) (boxChain R p))
        (push R (g ≫ intoLocal q) (boxChain R q))) := by
  obtain ⟨h,hh⟩ := radial (p+q)
  have hs := fundamental_of_same R (orderedLocal_of_cube R hf hg hh hc)
    (comparison_of_box R _ hb h hh).2
  have ht := fundamental_push R (splitLocal p q) (isoQuasi R _) hs
  rw [← push_comp,Category.assoc] at ht
  have eq : joinLocal p q ≫ splitLocal p q = 𝟙 _ := by
    rw [← cancel_epi (splitLocal p q), ← Category.assoc, local_split_join, Category.id_comp, Category.comp_id]
  rw [eq,Category.comp_id,push_cross,← push_comp,← push_comp] at ht
  exact ht

end Product

section Detection
variable (R : Type u) [CommRing R]

abbrev BoxGroup (n : ℕ) := relativeHomology R R (cube n) (n : ℤ)

def boxClass (n : ℕ) : BoxGroup R n :=
  classOf R _ _ _ (boxCycle R n)

theorem boxRank (n : ℕ) : Nonempty (BoxGroup R n ≃ₗ[R] R) := by
  obtain ⟨f,hf⟩ := radial n
  have := hf.1
  obtain ⟨e⟩ := (JointTopology.Singular.diskHomology R R n n).1 rfl
  exact ⟨((asIso ((relativeHomologyFunctor R R n).map f)).toLinearEquiv).trans e⟩

lemma generator_of_functional (m : ℕ) (x : BoxGroup R m) (l : BoxGroup R m →ₗ[R] R)
    (hl : l x = 1) : IsGenerator R x := by
  obtain ⟨e⟩ := boxRank R m
  apply (P202.LocalOrientation.generator_map_iff R e x).mp
  apply (P202.LocalOrientation.generator_iff_isUnit R _).mpr
  have h : e x * l (e.symm 1) = 1 := by
    rw [← smul_eq_mul, ← map_smul, ← map_smul, smul_eq_mul, mul_one, e.symm_apply_apply, hl]
  exact ⟨⟨_,_,h,(mul_comm _ _).trans h⟩,rfl⟩

lemma fundamental_step (m : ℕ) (d : BoxGroup R (m+1) →ₗ[R] BoxGroup R m)
    (hd : d (boxClass R (m+1)) = (-1 : ℤ)^m • boxClass R m)
    (h : Fundamental R (cube m) (boxChain R m)) :
    Fundamental R (cube (m+1)) (boxChain R (m+1)) := by
  obtain ⟨_,⟨_,rfl⟩,hg⟩ := h
  let e := P202.LocalOrientation.generatorEquiv R (boxClass R m) hg
  have he : e.symm (boxClass R m) = 1 := by
    apply e.injective
    rw [e.apply_symm_apply]
    exact (one_smul R (boxClass R m)).symm
  refine ⟨boxClass R (m+1),⟨boxCycle R _,rfl⟩, generator_of_functional R _ _
    ((-1 : ℤ)^m • (e.symm.toLinearMap.comp d)) ?_⟩
  simp only [LinearMap.smul_apply, LinearMap.comp_apply, hd, LinearEquiv.coe_coe, map_zsmul, he,
    smul_smul, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_smul]

theorem comparison_of_steps
    (step : ∀ m, ∃ d : BoxGroup R (m+1) →ₗ[R] BoxGroup R m,
      d (boxClass R (m+1)) = (-1 : ℤ)^m • boxClass R m) (n : ℕ) :
    QuasiIso (relativeMap (ordinaryFunctor R R) (intoLocal n)) ∧
    Fundamental R (cube n) (boxChain R n) ∧
    ∀ f, Radial n f →
      Fundamental R (diskPair n) (push R f (boxChain R n)) ∧
      Fundamental R (punctured n) (push R (f ≫ intoLocal n) (boxChain R n)) := by
  have h : Fundamental R (cube n) (boxChain R n) := by
    induction n with
    | zero => exact pointGenerator R
    | succ m ih =>
      obtain ⟨d,hd⟩ := step m
      exact fundamental_step R m d hd ih
  exact ⟨diskToLocal R n,h,comparison_of_box R n h⟩
end Detection

section RightUnit
variable (R : Type u) [CommRing R]

theorem join_zero_right (p : ℕ) (a : Chains R (cube p).space p) :
    push R (joinCube p 0) (cross R a (boxChain R 0)) = a := by
  let s := DiskSpec.vertex (X := (cube 0).space) (fun _ => 0)
  change act R (joinCube p 0).map (p+0)
    (shuffleComponent R _ _ p 0 (a ⊗ₜ[R] Finsupp.single s 1)) = a
  induction a using Finsupp.induction_linear with
  | zero => simp only [TensorProduct.zero_tmul]; erw [map_zero]
  | add a b ha hb => simp only [TensorProduct.add_tmul,map_add,ha,hb]
  | single t r =>
    have h : shuffleComponent R (cube p).space (cube 0).space p 0
        (Finsupp.single t 1 ⊗ₜ[R] Finsupp.single s 1) =
        Finsupp.single (shuffleSimplex (zeroRight p) t s) 1 :=
      P202.ShuffleModel.component_zero_right R _ _ p t s
    have hs : shuffleComponent R (cube p).space (cube 0).space p 0
        (Finsupp.single t r ⊗ₜ[R] Finsupp.single s 1) =
        Finsupp.single (shuffleSimplex (zeroRight p) t s) r := by
      rw [show Finsupp.single t r = r • Finsupp.single t (1 : R) by simp,
        ← TensorProduct.smul_tmul', map_smul, h]
      simp
    rw [hs]
    refine (P202.SingularChains.chainMap_single R R (joinCube p 0).map _ _ _).trans ?_
    congr 1
    apply (simplexEquiv _ _).injective
    rw [P202.SingularChains.simplexEquiv_postcomp]
    ext z
    funext i
    change Fin.append (simplexEquiv (cube p).space p t (z.map id))
      (simplexEquiv (cube 0).space 0 s (z.map (zeroRight p).vertical)) (Fin.castAdd 0 i) = _
    rw [Fin.append_left, Convexity.StdSimplex.map_id]
    rfl

theorem orderedCube_zero_right (p : ℕ) :
    Same R (cube (p+0)) (push R (joinCube p 0) (cross R (boxChain R p) (boxChain R 0)))
      (boxChain R (p+0)) := by
  rw [join_zero_right]
  exact ⟨boxClass R p,⟨boxCycle R p,rfl⟩,⟨boxCycle R p,rfl⟩⟩
end RightUnit

open P202Specs.ChainLES CategoryTheory.Limits
section FinalFace

abbrev rest (n : ℕ) : Pair := ⟨(cube (n+1)).space,
  {x | (∃ i : Fin n, x i.castSucc = 0 ∨ x i.castSucc = 1) ∨ x (Fin.last n) = 0}⟩

lemma rest_subset (n : ℕ) : (rest n).subspace ⊆ (cube (n+1)).subspace := by
  rintro x (⟨i,h⟩ | h)
  · exact ⟨i.castSucc,h⟩
  · exact ⟨Fin.last n,Or.inl h⟩

abbrev facePair (n : ℕ) : Pair := ⟨(cube (n+1)).sub, Subtype.val ⁻¹' (rest n).subspace⟩

abbrev cut (n : ℕ) : P202Specs.Excision.Data.{0} where
  pair := facePair n
  removed := {x | x.val (Fin.last n) = 0}
  subset := fun _ h => Or.inr h
  closure_subset := by
    have hc : Continuous (fun x : (facePair n).space => x.val (Fin.last n)) :=
      (continuous_apply _).comp continuous_subtype_val
    rw [(isClosed_eq hc continuous_const).closure_eq]
    refine subset_trans (b := {x : (facePair n).space | x.val (Fin.last n) ≠ 1})
      (fun x h => by change x.val (Fin.last n) = 0 at h; exact fun he => zero_ne_one (h.symm.trans he))
      (interior_maximal ?_ (isClosed_eq hc continuous_const).isOpen_compl)
    intro x hx
    obtain ⟨i,hi⟩ := x.property
    rcases Fin.eq_castSucc_or_eq_last i with ⟨j,rfl⟩ | rfl
    · exact Or.inl ⟨j,hi⟩
    · exact Or.inr (hi.resolve_right hx)

def dropLast (n : ℕ) : (cut n).excised ⟶ cube n where
  map := TopCat.ofHom ⟨fun x i => x.val.val i.castSucc, by
    exact continuous_pi fun _ => (continuous_apply _).comp
      (continuous_subtype_val.comp continuous_subtype_val)⟩
  mapsTo := fun x h => (show x.val.val ∈ (rest n).subspace from h).resolve_right x.property

def putLast (n : ℕ) (t : unitInterval) : (cube n).space ⟶ (cube (n+1)).space :=
  TopCat.ofHom ⟨fun x : Cube n => Fin.append x (fun _ : Fin 1 => t), by
    apply continuous_pi
    intro i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simp only [Fin.append_left]; exact continuous_apply _
    · simp only [Fin.append_right]; exact continuous_const⟩

lemma put_first (x : Cube n) (i : Fin n) (t : unitInterval) :
    putLast n t x i.castSucc = x i := Fin.append_left x (fun _ : Fin 1 => t) i

lemma put_last (x : Cube n) (t : unitInterval) :
    putLast n t x (Fin.last n) = t := Fin.append_right x (fun _ : Fin 1 => t) 0

def topFace (n : ℕ) : cube n ⟶ (cut n).excised where
  map := TopCat.ofHom ⟨fun x => ⟨⟨putLast n 1 x, Fin.last n, Or.inr (put_last x 1)⟩,
    fun he => one_ne_zero ((put_last x 1).symm.trans he)⟩,
    ((putLast n 1).hom.continuous.subtype_mk _).subtype_mk _⟩
  mapsTo := by
    rintro x ⟨i,hi⟩
    exact Or.inl ⟨i, by change putLast n 1 x i.castSucc = 0 ∨ putLast n 1 x i.castSucc = 1
                        rw [put_first]; exact hi⟩

lemma top_drop (n : ℕ) : topFace n ≫ dropLast n = 𝟙 _ := by
  apply PairMap.ext
  ext x
  funext i
  exact put_first x i 1

variable (R : Type u) [CommRing R]

private abbrev absChain {X : TopCat.{0}} {m : ℕ} (a : Chains R X m) :=
  (ordinaryNonnegativeIso R R X m).inv a

private lemma abs_boundary {X : TopCat.{0}} (m : ℕ) (a : Chains R X (m+1)) :
    (ordinaryComplex R R X).d (m+1 : ℕ) m (absChain R a) =
      absChain R (X := X) (m := m) (boundary R R X m a) := by
  have h := P202.SingularChains.ordinary_boundary R R X m
  have he := congrArg (fun f => f ≫ (ordinaryNonnegativeIso R R X m).inv) h
  simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id] at he
  exact DFunLike.congr_fun (congrArg ModuleCat.Hom.hom he) a

private lemma abs_inclusion (P : Pair.{0}) {m : ℕ} (a : Chains R P.sub m) :
    (inclusion (ordinaryFunctor R R) P).f m (absChain R a) = absChain R (act R P.inclusion m a) := by
  have h : (ordinaryNonnegativeIso R R P.sub m).inv ≫ (inclusion (ordinaryFunctor R R) P).f m =
      (inclusion (chainFunctor R R) P).f m ≫ (ordinaryNonnegativeIso R R P.space m).inv := by
    rw [← cancel_mono (ordinaryNonnegativeIso R R P.space m).hom, Category.assoc,
      ordinary_inclusion_degree, Iso.inv_hom_id_assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  exact DFunLike.congr_fun (congrArg ModuleCat.Hom.hom h) a

private lemma delta_class {S : ShortComplex (ChainComplex (ModuleCat.{u} R) ℤ)}
    (hs : DegreewiseShortExact S) (i j : ℤ) (hij : (ComplexShape.down ℤ).Rel i j)
    (a : S.X₂.X i) (b : S.X₁.X j) (hb : S.f.f j b = S.X₂.d i j a)
    (ha : S.X₃.d i (i-1) (S.g.f i a) = 0)
    (hc : S.X₁.d j (j-1) b = 0) :
    connecting hs i j hij (classOf R S.X₃ i (S.g.f i a) ha) =
      classOf R S.X₁ j b hc := by
  have he : i-1 = j := by simp at hij; omega
  subst j
  exact (shortExact_of_degreewise_shortExact S hs).δ_apply i _ hij _ ha a rfl b hb _ (by simp)

private abbrev boundaryMap (n : ℕ) :=
  connecting (P202.RelativeSingularChains.ordinary_short_exact R R (cube (n+1)))
    (n+1 : ℕ) (n : ℤ) (by simp) ≫
    homologyMap (projection (ordinaryFunctor R R) (facePair n)) (n : ℤ)

private lemma boundaryMap_apply (n : ℕ) (a : Chains R (cube (n+1)).space (n+1))
    (b : Chains R (cube (n+1)).sub n)
    (hb : act R (cube (n+1)).inclusion n b = boundary R R (cube (n+1)).space n a)
    {x : BoxGroup R (n+1)} (hx : Represents R (cube (n+1)) a x) :
    Represents R (facePair n) b (boundaryMap R n x) := by
  let S := sequence (ordinaryFunctor R R) (cube (n+1))
  have hs := P202.RelativeSingularChains.ordinary_short_exact R R (cube (n+1))
  have he : S.f.f n (absChain R b) = S.X₂.d (n+1 : ℕ) n (absChain R a) :=
    (abs_inclusion R _ b).trans ((congrArg (absChain R (X := (cube (n+1)).space) (m := n))
      hb).trans (abs_boundary R n a).symm)
  have hc : S.X₁.d n ((n : ℤ)-1) (absChain R b) = 0 :=
    (shortExact_of_degreewise_shortExact S hs).d_eq_zero_of_f_eq_d_apply
      (n+1 : ℕ) n _ _ he _
  obtain ⟨ha,rfl⟩ := hx
  have hδ := delta_class R (S := S) hs (n+1 : ℕ) n (by simp) (absChain R a) (absChain R b)
    he ha hc
  let F := projection (ordinaryFunctor R R) (facePair n)
  have hc' : (ordinary R R (facePair n)).d n ((n : ℤ)-1) (F.f n (absChain R b)) = 0 := by
    rw [← ModuleCat.comp_apply, F.comm, ModuleCat.comp_apply]
    change F.f ((n : ℤ)-1) (S.X₁.d n ((n : ℤ)-1) (absChain R b)) = _
    rw [hc,map_zero]
  refine ⟨hc',?_⟩
  exact (P202.MayerVietoris.classOf_map.{u,0} F _ _ hc hc').symm.trans
    (congrArg (fun z => homologyMap F (n : ℤ) z) hδ.symm)

private lemma cut_iso (n : ℕ) :
    IsIso ((relativeHomologyFunctor R R n).map (cut n).inclusion) := by
  have h := (quasiIso_iff _).mp (JointTopology.Singular.ordinaryExcision R (cut n)) (n : ℤ)
  exact (quasiIsoAt_iff_isIso_homologyMap _ _).mp h

def detect (n : ℕ) : BoxGroup R (n+1) →ₗ[R] BoxGroup R n :=
  letI := cut_iso R n
  (boundaryMap R n ≫ inv ((relativeHomologyFunctor R R n).map (cut n).inclusion) ≫
    (relativeHomologyFunctor R R n).map (dropLast n)).hom

private lemma detect_eq (n : ℕ) (x : BoxGroup R (n+1)) (y : BoxGroup R n)
    (h : boundaryMap R n x =
      (relativeHomologyFunctor R R n).map (topFace n ≫ (cut n).inclusion) y) :
    detect R n x = y := by
  have := cut_iso R n
  let F := relativeHomologyFunctor R R (n : ℤ)
  change (boundaryMap R n ≫ inv (F.map (cut n).inclusion) ≫ F.map (dropLast n)) x = _
  have hc : F.map (topFace n ≫ (cut n).inclusion) ≫ inv (F.map (cut n).inclusion) ≫ F.map (dropLast n) = 𝟙 _ := by
    rw [F.map_comp, Category.assoc, IsIso.hom_inv_id_assoc, ← F.map_comp, top_drop, F.map_id]
  exact (congrArg (fun z => (inv (F.map (cut n).inclusion) ≫ F.map (dropLast n)) z) h).trans
    (DFunLike.congr_fun (congrArg ModuleCat.Hom.hom hc) y)

private lemma represents_unique {P : Pair.{0}} {m : ℕ} {a b : Chains R P.space m}
    {x y : relativeHomology R R P m} (hx : Represents R P a x) (hy : Represents R P b y)
    (he : rel R P a = rel R P b) : x = y := by
  obtain ⟨ha,rfl⟩ := hx
  obtain ⟨hb,rfl⟩ := hy
  simp only [he]

private lemma act_comp {X Y Z : TopCat.{0}} (f : X ⟶ Y) (g : Y ⟶ Z)
    {m : ℕ} (a : Chains R X m) :
    act R g m (act R f m a) = act R (f ≫ g) m a := by
  unfold act chainMap
  rw [Functor.map_comp]
  rfl

private def restInc (n : ℕ) : (rest n).sub ⟶ (facePair n).space :=
  TopCat.ofHom ⟨fun x => ⟨x.val,rest_subset n x.property⟩,continuous_subtype_val.subtype_mk _⟩

private def HasTop (n : ℕ) (a : Chains R (cube (n+1)).space (n+1))
    (b : Chains R (cube n).space n) : Prop :=
  ∃ c : Chains R (rest n).sub n, boundary R R (cube (n+1)).space n a =
    act R (Y := (cube (n+1)).space) (rest n).inclusion n c + act R (putLast n 1) n b

private lemma detect_apply {a : Chains R (cube (n+1)).space (n+1)}
    {b : Chains R (cube n).space n} {y : BoxGroup R n}
    (h : HasTop R n a b) (hy : Represents R (cube n) b y) :
    ∃ x, Represents R (cube (n+1)) a x ∧ detect R n x = y := by
  obtain ⟨c,hc⟩ := h
  let f := topFace n ≫ (cut n).inclusion
  let z : Chains R (cube (n+1)).sub n := act R (Y := (cube (n+1)).sub) (restInc n) n c + act R (Y := (cube (n+1)).sub) f.map n b
  have hz : act R (cube (n+1)).inclusion n z = boundary R R (cube (n+1)).space n a := by
    unfold z
    erw [map_add, act_comp, act_comp, hc]
    rfl
  have ha : (ordinary R R (cube (n+1))).d (n+1 : ℕ) (((n+1 : ℕ) : ℤ)-1)
      (rel R (cube (n+1)) a) = 0 := by
    rw [show ((n+1 : ℕ) : ℤ)-1 = (n : ℤ) by omega, rel_boundary]
    exact rel_supported R _ ⟨z,hz⟩
  let x := classOf R _ _ _ ha
  have hx : Represents R (cube (n+1)) a x := ⟨ha,rfl⟩
  refine ⟨x,hx,detect_eq R n x y ?_⟩
  apply represents_unique R (boundaryMap_apply R n a z hz hx) (represents_push R f hy)
  have h0 := rel_supported R (facePair n) (support_map R (facePair n) (restInc n)
    (fun x => x.property) c)
  unfold rel at h0 ⊢
  unfold z
  simp only [map_add, h0, zero_add]
  rfl

private lemma rep_ι {P : Pair.{0}} {m : ℕ} {a : Chains R P.space m}
    {x : relativeHomology R R P m} (hx : Represents R P a x) :
    (ordinary R R P).homologyι m x = (ordinary R R P).pOpcycles m (rel R P a) := by
  obtain ⟨ha,rfl⟩ := hx
  let K := ordinary R R P
  let z := K.cyclesMk (rel R P a) ((m : ℤ)-1) ((ComplexShape.down ℤ).next_eq' (by simp)) ha
  change K.homologyι m (K.homologyπ m z) = _
  rw [← ModuleCat.comp_apply, K.homology_π_ι, ModuleCat.comp_apply]
  have hz : K.iCycles m z = rel R P a := K.i_cyclesMk _ _ _ _
  rw [hz]

private lemma represents_iff {P : Pair.{0}} {m : ℕ} {a : Chains R P.space m}
    {x : relativeHomology R R P m} :
    Represents R P a x ↔ (ordinary R R P).homologyι m x =
      (ordinary R R P).pOpcycles m (rel R P a) := by
  refine ⟨rep_ι R,fun he => ?_⟩
  let K := ordinary R R P
  have ha : K.d m ((m : ℤ)-1) (rel R P a) = 0 := by
    have h := congrArg (fun z => K.fromOpcycles m ((m : ℤ)-1) z) he
    change K.fromOpcycles _ _ (K.homologyι _ _) = K.fromOpcycles _ _ (K.pOpcycles _ _) at h
    rw [← ModuleCat.comp_apply, ← ModuleCat.comp_apply, K.homologyι_comp_fromOpcycles,
      K.p_fromOpcycles] at h
    exact h.symm
  refine ⟨ha, (ModuleCat.mono_iff_injective (K.homologyι m)).mp inferInstance ?_⟩
  exact (rep_ι R (P := P) (a := a) (x := classOf R K _ _ ha) ⟨ha,rfl⟩).trans he.symm

private lemma rep_zsmul {P : Pair.{0}} {m : ℕ} {a : Chains R P.space m}
    {x : relativeHomology R R P m} (k : ℤ) (hx : Represents R P a x) :
    Represents R P (k • a) (k • x) := by
  rw [represents_iff, map_zsmul, rep_ι R hx]
  simp only [rel,map_zsmul]

private def endMap (t : unitInterval) : cube 0 ⟶ cube 1 :=
  ⟨TopCat.ofHom (ContinuousMap.const _ (fun _ : Fin 1 => t)),
    by rintro x ⟨i,_⟩; exact Fin.elim0 i⟩

private lemma cross_end (a : Chains R (cube n).space n) (t : unitInterval) :
    act R (joinCube n 1).map n (cross R a (endpoint R t)) = act R (putLast n t) n a := by
  have he : act R (endMap t).map 0 (boxChain R 0) = endpoint R t :=
    P202.SingularChains.chainMap_single R R (endMap t).map _ _ _
  have h := cross_act R (𝟙 (cube n).space) (endMap t).map a (boxChain R 0)
  rw [act_id,he] at h
  have hj := join_zero_right R n a
  change act R (joinCube n 0).map n _ = a at hj
  have eq : productMap (𝟙 (cube n).space) (endMap t).map ≫ (joinCube n 1).map =
      (joinCube n 0).map ≫ putLast n t := by
    ext z
    change Fin.append z.1 (fun _ : Fin 1 => t) =
      Fin.append (Fin.append z.1 z.2) (fun _ : Fin 1 => t)
    have hz : Fin.append z.1 z.2 = z.1 := by funext i; exact Fin.append_left z.1 z.2 i
    rw [hz]
  erw [← h,act_comp,eq,← act_comp,hj]
  rfl

private lemma bd_act {X Y : TopCat.{0}} (f : X ⟶ Y) (m : ℕ) (a : Chains R X (m+1)) :
    boundary R R Y m (act R f (m+1) a) = act R f m (boundary R R X m a) :=
  DFunLike.congr_fun (congrArg ModuleCat.Hom.hom ((chainMap R R f).comm (m+1) m)) a

private lemma box_top (m : ℕ) :
    HasTop R m (boxChain R (m+1)) ((-1 : ℤ)^m • boxChain R m) := by
  let f : side m ⟶ rest m :=
    ⟨(joinCube m 1).map,by
      rintro z ⟨i,hi⟩
      exact Or.inl ⟨i,by
        change Fin.append z.1 z.2 (Fin.castAdd 1 i) = 0 ∨ Fin.append z.1 z.2 (Fin.castAdd 1 i) = 1
        rw [Fin.append_left]; exact hi⟩⟩
  have hv := support_push R f (lateral_support R m)
  have hb := support_map R (rest m) (putLast m 0) (fun x => Or.inr (put_last x 0)) (boxChain R m)
  obtain ⟨v,hv⟩ := hv
  obtain ⟨b,hb⟩ := hb
  refine ⟨v - (-1 : ℤ)^m • b,?_⟩
  have hcap : act R (joinCube m 1).map m (caps R m) =
      act R (putLast m 1) m (boxChain R m) - act R (putLast m 0) m (boxChain R m) := by
    unfold caps cross
    rw [TensorProduct.tmul_sub, map_sub, map_sub]
    exact congrArg₂ (· - ·) (cross_end R (boxChain R m) 1) (cross_end R (boxChain R m) 0)
  have he : act R (rest m).inclusion m v =
      (show Chains R (cube (m+1)).space m from
        boundary R R (cube (m+1)).space m (boxChain R (m+1))) -
      (-1 : ℤ)^m • (act R (putLast m 1) m (boxChain R m) - act R (putLast m 0) m (boxChain R m)) := by
    rw [← hcap, hv, boxChain]
    unfold lateral
    dsimp only
    rw [map_sub,map_zsmul]
    exact congrArg (fun z : Chains R (cube (m+1)).space m =>
      z - (-1 : ℤ)^m • act R (joinCube m 1).map m (caps R m))
      (bd_act R (joinCube m 1).map m (cross R (boxChain R m) (Finsupp.single edge 1))).symm
  rw [map_sub,map_zsmul,he,hb,map_zsmul,smul_sub]
  abel

lemma detect_box (m : ℕ) : detect R m (boxClass R (m+1)) = (-1 : ℤ)^m • boxClass R m := by
  have h : Represents R (cube m) (boxChain R m) (boxClass R m) := ⟨boxCycle R m,rfl⟩
  obtain ⟨_,⟨_,rfl⟩,he⟩ := detect_apply R (box_top R m) (rep_zsmul R _ h)
  exact he
end FinalFace

theorem comparison : comparison_type.{u} := by
  intro R _ n
  exact comparison_of_steps R (fun m => ⟨detect R m,detect_box R m⟩) n

section Leibniz
variable (R : Type u) [CommRing R] {p q : ℕ}

private def RelCycle (P : Pair.{0}) {m : ℕ} (a : Chains R P.space m) : Prop :=
  (ordinary R R P).d m ((m : ℤ)-1) (rel R P a) = 0

private lemma of_rel_zero (P : Pair.{0}) {m : ℕ} (a : Chains R P.space m)
    (ha : rel R P a = 0) : supported R P a := by
  have hs := P202.RelativeSingularChains.ordinary_short_exact R R P
  obtain ⟨c,hc⟩ := (ShortComplex.moduleCat_exact_iff _).mp (hs m).exact (absChain R a) ha
  let b := (ordinaryNonnegativeIso R R P.sub m).hom c
  have hb : absChain R (X := P.sub) (m := m) b = c := by
    unfold absChain b
    rw [← ModuleCat.comp_apply, Iso.hom_inv_id]
    rfl
  refine ⟨b,?_⟩
  apply (ModuleCat.mono_iff_injective (ordinaryNonnegativeIso R R P.space m).inv).mp inferInstance
  change absChain R _ = absChain R a
  rw [← abs_inclusion, hb]
  exact hc

private lemma cycle_bd {P : Pair.{0}} {a : Chains R P.space (p+1)} (ha : RelCycle R P a) :
    supported R P (boundary R R P.space p a) := by
  apply of_rel_zero
  unfold RelCycle at ha
  rw [show ((p+1 : ℕ) : ℤ)-1 = (p : ℤ) by omega,rel_boundary] at ha
  exact ha

private lemma cross_left_image {P : Pair.{0}} {Y : TopCat.{0}} {a : Chains R P.space p}
    (ha : supported R P a) (b : Chains R Y q) :
    ∃ c : Chains R (productSpace P.sub Y) (p+q),
      cross R a b = act R (productMap P.inclusion (𝟙 Y)) (p+q) c := by
  obtain ⟨d,rfl⟩ := ha
  refine ⟨cross R d b,?_⟩
  rw [cross_act,act_id]

private lemma cross_right_image {Q : Pair.{0}} {X : TopCat.{0}} (a : Chains R X p)
    {b : Chains R Q.space q} (hb : supported R Q b) :
    ∃ c : Chains R (productSpace X Q.sub) (p+q),
      cross R a b = act R (productMap (𝟙 X) Q.inclusion) (p+q) c := by
  obtain ⟨d,rfl⟩ := hb
  refine ⟨cross R a d,?_⟩
  rw [cross_act,act_id]

private lemma cast_bd_iff {X : TopCat.{0}} {k l : ℕ} (h : k = l)
    (c : Chains R X (k+1)) (d : Chains R X k) :
    boundary R R X l (castChains R (congrArg Nat.succ h) c) = castChains R h d ↔
    boundary R R X k c = d := by subst l; rfl

private lemma cast_act {X Y : TopCat.{0}} {k l : ℕ} (h : k = l)
    (f : X ⟶ Y) (a : Chains R X k) :
    castChains R h (act R f k a) = act R f l (castChains R h a) := by subst l; rfl

private lemma cross_bd_right {P : Pair.{0}} {Y : TopCat.{0}} {a : Chains R P.space p}
    (ha : RelCycle R P a) (b : Chains R Y (q+1)) :
    ∃ c : Chains R (productSpace P.sub Y) (p+q),
    boundary R R (productSpace P.space Y) (p+q) (cross R (p := p) (q := q+1) a b) =
      act R (productMap P.inclusion (𝟙 Y)) (p+q) c +
      (-1 : ℤ)^p • cross R a (boundary R R Y q b) := by
  cases p with
  | zero =>
    refine ⟨0,?_⟩
    rw [map_zero,zero_add (_ : Chains R (productSpace P.space Y) (0+q)),pow_zero,one_smul]
    apply (cast_bd_iff R (Nat.zero_add q) _ _).mp
    exact P202.EilenbergZilber.boundary_shuffle_zero_left R P.space Y q a b
  | succ p =>
    obtain ⟨c,hc⟩ := cross_left_image R (cycle_bd R ha) b
    let e : p+(q+1) = p+1+q := by omega
    refine ⟨castChains R e c,?_⟩
    have h := P202.EilenbergZilber.boundary_shuffle_positive R P.space Y p q a b
    have h' : boundary R R (productSpace P.space Y) (p+(q+1))
        (castChains R (congrArg Nat.succ e.symm) (cross R (p := p+1) (q := q+1) a b)) =
        cross R (boundary R R P.space p a) b +
        (-1 : ℤ)^(p+1) • castChains R e.symm (cross R a (boundary R R Y q b)) := h
    apply (cast_bd_iff R e.symm _ _).mp
    rw [h',hc,map_add,map_zsmul,cast_act]
    have aux {X : TopCat.{0}} {i j : ℕ} (h : i=j) (z : Chains R X i) :
        castChains R h.symm (castChains R h z) = z := by subst j; rfl
    rw [aux]

private lemma cross_bd_left {Q : Pair.{0}} {X : TopCat.{0}} (a : Chains R X (p+1))
    {b : Chains R Q.space q} (hb : RelCycle R Q b) :
    ∃ c : Chains R (productSpace X Q.sub) (p+q),
    boundary R R (productSpace X Q.space) (p+q)
      (castChains R (by omega : p+1+q = p+q+1) (cross R a b)) =
      cross R (boundary R R X p a) b + act R (productMap (𝟙 X) Q.inclusion) (p+q) c := by
  cases q with
  | zero =>
    refine ⟨0,?_⟩
    rw [map_zero, add_zero (_ : Chains R (productSpace X Q.space) (p+0))]
    exact P202.EilenbergZilber.boundary_shuffle_zero_right R X Q.space p a b
  | succ q =>
    obtain ⟨c,hc⟩ := cross_right_image R a (cycle_bd R hb)
    let e : p+1+q = p+(q+1) := by omega
    refine ⟨(-1 : ℤ)^(p+1) • castChains R e c,?_⟩
    have h := P202.EilenbergZilber.boundary_shuffle_positive R X Q.space p q a b
    have h' : boundary R R (productSpace X Q.space) (p+q+1)
        (castChains R (by omega : p+1+(q+1)=p+q+1+1) (cross R a b)) =
        cross R (boundary R R X p a) b +
        (-1 : ℤ)^(p+1) • castChains R e (cross R a (boundary R R Q.space q b)) := h
    refine h'.trans ?_
    rw [hc,cast_act,map_zsmul]
end Leibniz

section CubeOrder
variable {p q : ℕ}

private lemma join_left_rest (p q : ℕ)
    (x : productSpace (cube p).sub (cube (q+1)).space) :
    (productMap (cube p).inclusion (𝟙 (cube (q+1)).space) ≫ (joinCube p (q+1)).map) x ∈
      (rest (p+q)).subspace := by
  obtain ⟨i,hi⟩ := x.1.property
  refine Or.inl ⟨Fin.castAdd q i,?_⟩
  change Fin.append x.1.val x.2 (Fin.castAdd (q+1) i) = 0 ∨
    Fin.append x.1.val x.2 (Fin.castAdd (q+1) i) = 1
  rw [Fin.append_left]
  exact hi

private lemma join_right_rest (p q : ℕ)
    (x : productSpace (cube p).space (rest q).sub) :
    (productMap (𝟙 (cube p).space) (rest q).inclusion ≫ (joinCube p (q+1)).map) x ∈
      (rest (p+q)).subspace := by
  rcases x.2.property with ⟨i,hi⟩ | h
  · refine Or.inl ⟨Fin.natAdd p i,?_⟩
    change Fin.append x.1 x.2.val (Fin.natAdd p i.castSucc) = 0 ∨
      Fin.append x.1 x.2.val (Fin.natAdd p i.castSucc) = 1
    rw [Fin.append_right]
    exact hi
  · right
    change Fin.append x.1 x.2.val (Fin.natAdd p (Fin.last q)) = 0
    rw [Fin.append_right]
    exact h

private lemma join_top (p q : ℕ) :
    productMap (𝟙 (cube p).space) (putLast q 1) ≫ (joinCube p (q+1)).map =
      (joinCube p q).map ≫ putLast (p+q) 1 := by
  ext x
  exact (Fin.append_assoc x.1 x.2 (fun _ : Fin 1 => (1 : unitInterval))).symm

variable (R : Type u) [CommRing R]

private def joined (p q : ℕ) : Chains R (cube (p+q)).space (p+q) :=
  push R (joinCube p q) (cross R (boxChain R p) (boxChain R q))

private lemma joined_top (p q : ℕ) :
    HasTop R (p+q) (joined R p (q+1)) ((-1 : ℤ)^(p+q) • joined R p q) := by
  have hcycle : RelCycle R (cube p) (boxChain R p) := boxCycle R p
  obtain ⟨c,hc⟩ := cross_bd_right R hcycle (boxChain R (q+1))
  obtain ⟨d,hd⟩ := box_top R q
  let J : productSpace (cube p).space (cube (q+1)).space ⟶ (cube (p+q+1)).space := (joinCube p (q+1)).map
  let A := productMap (cube p).inclusion (𝟙 (cube (q+1)).space)
  let B := productMap (𝟙 (cube p).space) (rest q).inclusion
  obtain ⟨a,ha⟩ := support_map R (rest (p+q)) (A ≫ J) (join_left_rest p q) c
  obtain ⟨b,hb⟩ := support_map R (rest (p+q)) (B ≫ J) (join_right_rest p q)
    (cross R (boxChain R p) d)
  have h1 := cross_act R (𝟙 (cube p).space) (rest q).inclusion (boxChain R p) d
  have h2 := cross_act R (𝟙 (cube p).space) (putLast q 1) (boxChain R p) (boxChain R q)
  rw [act_id] at h1 h2
  have he : cross R (boxChain R p) (boundary R R (cube (q+1)).space q (boxChain R (q+1))) =
      act R B (p+q) (cross R (boxChain R p) d) +
        (-1 : ℤ)^q • act R (productMap (𝟙 (cube p).space) (putLast q 1)) (p+q)
          (cross R (boxChain R p) (boxChain R q)) := by
    rw [hd, map_zsmul, h2]
    unfold B
    rw [h1]
    unfold cross
    rw [TensorProduct.tmul_add,map_add,TensorProduct.tmul_smul, map_zsmul]
  refine ⟨a + (-1 : ℤ)^p • b,?_⟩
  have hbd := bd_act R J (p+q) (cross R (p := p) (q := q+1) (boxChain R p) (boxChain R (q+1)))
  refine hbd.trans ?_
  rw [hc,he,map_add,map_zsmul,map_add,map_zsmul,act_comp,act_comp,act_comp,join_top,
    map_add,map_zsmul,ha,hb,map_zsmul,pow_add,
    smul_add,smul_smul,add_assoc (_ : Chains R (cube (p+q+1)).space (p+q))]
  exact congrArg (fun z : Chains R (cube (p+q+1)).space (p+q) =>
    act R (A ≫ J) (p+q) c + ((-1 : ℤ)^p • act R (B ≫ J) (p+q) (cross R (boxChain R p) d) +
      ((-1 : ℤ)^p * (-1 : ℤ)^q) • z))
    (act_comp R (joinCube p q).map (putLast (p+q) 1) (cross R (boxChain R p) (boxChain R q))).symm

lemma detect_injective (m : ℕ) : Function.Injective (detect R m) := by
  have hg (k : ℕ) : IsGenerator R (boxClass R k) := by
    obtain ⟨_,⟨_,rfl⟩,h⟩ := (comparison R k).2.1
    exact h
  intro x y h
  obtain ⟨r,rfl⟩ := (hg (m+1)).surjective x
  obtain ⟨s,rfl⟩ := (hg (m+1)).surjective y
  change detect R m (r • boxClass R (m+1)) = detect R m (s • boxClass R (m+1)) at h
  rw [map_smul,map_smul,detect_box,smul_comm r,smul_comm s] at h
  have h' := congrArg (fun z => (-1 : ℤ)^m • z) h
  simp only [smul_smul,← mul_pow,neg_one_mul,neg_neg,one_pow,one_smul] at h'
  rw [(hg m).injective h']

theorem orderedCube (p q : ℕ) :
    Same R (cube (p+q)) (push R (joinCube p q) (cross R (boxChain R p) (boxChain R q)))
      (boxChain R (p+q)) := by
  induction q with
  | zero => exact orderedCube_zero_right R p
  | succ q ih =>
    obtain ⟨_,hx,⟨_,rfl⟩⟩ := ih
    have hy : Represents R (cube (p+q)) (joined R p q) (boxClass R (p+q)) := hx
    obtain ⟨x,hx',he⟩ := detect_apply R (joined_top R p q) (rep_zsmul R _ hy)
    have h := detect_injective R (p+q) (he.trans (detect_box R (p+q)).symm)
    subst x
    exact ⟨_,hx',⟨boxCycle R _,rfl⟩⟩

end CubeOrder

section Representatives
variable (R : Type u) [CommRing R] {p q : ℕ} {P Q : Pair.{0}}

private def modBd (T : Pair.{0}) (m : ℕ) :
    Chains R T.space m →ₗ[R] (ordinary R R T).opcycles m :=
  ((ordinary R R T).pOpcycles m).hom.comp
    (((projection (ordinaryFunctor R R) T).f m).hom.comp
      (ordinaryNonnegativeIso R R T.space m).inv.hom)

private lemma mod_rep {a : Chains R P.space p} {x : relativeHomology R R P p} :
    Represents R P a x ↔ (ordinary R R P).homologyι p x = modBd R P p a :=
  represents_iff R

private lemma mod_boundary (T : Pair.{0}) (m : ℕ) (a : Chains R T.space (m+1)) :
    modBd R T m (boundary R R T.space m a) = 0 := by
  change (ordinary R R T).pOpcycles m (rel R T (n := m) _) = _
  rw [← rel_boundary, ← ModuleCat.comp_apply, d_pOpcycles]
  rfl

private lemma mod_support (T : Pair.{0}) {m : ℕ} {a : Chains R T.space m}
    (h : supported R T a) : modBd R T m a = 0 := by
  change (ordinary R R T).pOpcycles m (rel R T a) = _
  rw [rel_supported R T h,map_zero]

private lemma decompose {a b : Chains R P.space p} (h : Same R P a b) :
    ∃ (z : Chains R P.space (p+1)) (w : Chains R P.space p), supported R P w ∧
      a - b = (show Chains R P.space p from boundary R R P.space p z) + w := by
  obtain ⟨x,ha,hb⟩ := h
  let K := ordinary R R P
  have he : (K.sc p).pOpcycles (rel R P a) = (K.sc p).pOpcycles (rel R P b) :=
    (rep_ι R ha).symm.trans (rep_ι R hb)
  obtain ⟨z,hz⟩ := ((K.sc p).moduleCat_pOpcycles_eq_iff _ _).mp he
  have hp : (ComplexShape.down ℤ).prev (p : ℤ) = ((p+1 : ℕ) : ℤ) :=
    (ComplexShape.down ℤ).prev_eq' (by simp)
  have hh : ∃ z : K.X ((ComplexShape.down ℤ).prev (p : ℤ)),
      K.d _ p z = rel R P a - rel R P b := ⟨z,hz⟩
  rw [hp] at hh
  obtain ⟨y,hy⟩ := hh
  have hs := P202.RelativeSingularChains.ordinary_short_exact R R P
  obtain ⟨c,hc⟩ := (hs (p+1 : ℕ)).surjective_g y
  let d : Chains R P.space (p+1) := (ordinaryNonnegativeIso R R P.space (p+1)).hom c
  have hd : rel R P d = y := by
    unfold rel d
    rw [← ModuleCat.comp_apply, Iso.hom_inv_id]
    exact hc
  let e : Chains R P.space p := boundary R R P.space p d
  refine ⟨d, a - b - e, of_rel_zero R P _ ?_, by abel⟩
  have he' : rel R P e = rel R P a - rel R P b := by
    unfold e
    rw [← rel_boundary,hd]
    exact hy
  unfold rel at he' ⊢
  simp only [map_sub,he',sub_self]

private abbrev quotientProduct (P Q : Pair.{0}) (m : ℕ) :
    Chains R (productSpace P.space Q.space) m →ₗ[R] (ordinary R R (prodPair P Q)).opcycles m :=
  modBd R (prodPair P Q) m

private lemma kill_left (P Q : Pair.{0}) {m : ℕ} (c : Chains R (productSpace P.sub Q.space) m) :
    quotientProduct R P Q m (act R (productMap P.inclusion (𝟙 Q.space)) m c) = 0 :=
  mod_support R _ (support_map R (prodPair P Q) (productMap P.inclusion (𝟙 Q.space))
    (fun x => Or.inl x.1.property) c)

private lemma kill_right (P Q : Pair.{0}) {m : ℕ} (c : Chains R (productSpace P.space Q.sub) m) :
    quotientProduct R P Q m (act R (productMap (𝟙 P.space) Q.inclusion) m c) = 0 :=
  mod_support R _ (support_map R (prodPair P Q) (productMap (𝟙 P.space) Q.inclusion)
    (fun x => Or.inr x.2.property) c)

private lemma mod_cross_left {a a' : Chains R P.space p} {b : Chains R Q.space q}
    (ha : Same R P a a') (hb : RelCycle R Q b) :
    quotientProduct R P Q (p+q) (cross R a b) = quotientProduct R P Q (p+q) (cross R a' b) := by
  obtain ⟨z,w,hw,hz⟩ := decompose R ha
  obtain ⟨d,hd⟩ := cross_left_image R hw b
  obtain ⟨c,hc⟩ := cross_bd_left R z hb
  have h := congrArg (quotientProduct R P Q (p+q)) hc
  have h0 := mod_boundary R (prodPair P Q) (p+q)
    (castChains R (by omega : p+1+q = p+q+1) (cross R z b))
  have h' : quotientProduct R P Q (p+q)
      (cross R (boundary R R P.space p z) b) = 0 := by
    rw [map_add,kill_right,add_zero] at h
    exact h.symm.trans h0
  have e : cross R a b - cross R a' b =
      cross R (boundary R R P.space p z) b + cross R w b := by
    unfold cross
    rw [← map_sub, ← TensorProduct.sub_tmul, hz, TensorProduct.add_tmul, map_add]
  rw [← sub_eq_zero, ← map_sub, e, map_add, h', hd, kill_left, zero_add]

private lemma mod_cross_right {a : Chains R P.space p} {b b' : Chains R Q.space q}
    (ha : RelCycle R P a) (hb : Same R Q b b') :
    quotientProduct R P Q (p+q) (cross R a b) = quotientProduct R P Q (p+q) (cross R a b') := by
  obtain ⟨z,w,hw,hz⟩ := decompose R hb
  obtain ⟨d,hd⟩ := cross_right_image R a hw
  obtain ⟨c,hc⟩ := cross_bd_right R ha z
  have h := congrArg (quotientProduct R P Q (p+q)) hc
  have h0 := mod_boundary R (prodPair P Q) (p+q) (cross R (p := p) (q := q+1) a z)
  have h' : quotientProduct R P Q (p+q)
      (cross R a (boundary R R Q.space q z)) = 0 := by
    have he : (-1 : ℤ)^p • quotientProduct R P Q (p+q)
        (cross R a (boundary R R Q.space q z)) = 0 := by
      rw [map_add,kill_left,zero_add,map_zsmul] at h
      exact h.symm.trans h0
    have he' := congrArg (fun x => (-1 : ℤ)^p • x) he
    simpa only [smul_smul,← mul_pow,neg_one_mul,neg_neg,one_pow,one_smul,smul_zero] using he'
  have e : cross R a b - cross R a b' =
      cross R a (boundary R R Q.space q z) + cross R a w := by
    unfold cross
    rw [← map_sub, ← TensorProduct.tmul_sub, hz, TensorProduct.tmul_add, map_add]
  rw [← sub_eq_zero, ← map_sub, e, map_add, h', hd, kill_right, zero_add]

theorem ordered_of_fundamental {a : Chains R P.space p} {b : Chains R Q.space q}
    (h : Fundamental R (prodPair P Q) (cross R a b)) : Ordered R P Q a b := by
  refine ⟨h,?_⟩
  intro r s c d hc hd
  have hr := mod_cross_left R hc (Q := Q) (b := d) hd.choose_spec.1.choose
  have hs := mod_cross_right R (P := P) (a := r • a) hc.choose_spec.2.choose hd
  obtain ⟨x,hx,_⟩ := h
  have hmul : cross R (r • a) (s • b) = (r*s) • cross R a b := by
    unfold cross
    rw [TensorProduct.smul_tmul_smul, map_smul]
  have hcd := hr.trans hs
  rw [hmul,map_smul] at hcd
  refine ⟨(r*s) • x, ?_, ?_⟩
  · rw [mod_rep,map_smul, (mod_rep R).mp hx]
    exact hcd.symm
  · rw [mod_rep,map_smul, (mod_rep R).mp hx,map_smul]

end Representatives

theorem ordered : ordered_type.{u} := by
  intro R _ p q
  have hb := (comparison R (p+q)).2.1
  have hc := orderedCube R p q
  have hp := product_of_cube R _ hc hb
  refine ⟨ordered_of_fundamental R hp,hc,?_⟩
  intro f g h hf hg hh
  exact ⟨ordered_of_fundamental R (diskProduct_of_cube R hf hg hp),
    ordered_of_fundamental R (localProduct_of_cube R hf hg hc hb),
    orderedLocal_of_cube R hf hg hh hc⟩

end JointTopology.DiskProduct
