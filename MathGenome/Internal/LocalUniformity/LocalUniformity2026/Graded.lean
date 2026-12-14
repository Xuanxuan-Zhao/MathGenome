import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.Graded
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.InvMulti
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.InvGrid

open scoped BigOperators

namespace LocalUniformity.Graded

open GradedSpec InvPolySpec InvMultidegreeDataSpec
open Classical

noncomputable section

universe u v w vP
variable {N : NilpotentLieGroup.{u,v}} {r : ℕ} {D : DegreeSet r}
variable {L : Filtration N D}

private theorem tag_injective : Function.Injective (index (D := D)) :=
  fun _ _ h => Subtype.ext (Subtype.ext h)

private theorem model_ext {x y : Model L}
    (h : ∀ a, (x a : N.Algebra) = (y a : N.Algebra)) : x = y :=
  funext fun a => Subtype.ext (h a)

private theorem project_apply (S : Set (Fin r → ℕ)) (x : Model L) (a : Tag D) :
    project L S x a = if index a ∈ S then x a else 0 := by
  by_cases h : index a ∈ S <;> simp [project, h]

private theorem mem_supported {S : Set (Fin r → ℕ)} {x : Model L} :
    x ∈ supported L S ↔ ∀ a : Tag D, index a ∉ S → x a = 0 := by
  change project L Sᶜ x = 0 ↔ _
  constructor
  · intro h a ha
    simpa [project_apply, ha] using congrFun h a
  · intro h
    funext a
    by_cases ha : index a ∈ S
    · simp [project_apply, ha]
    · simp [project_apply, ha, h a ha]

private theorem index_le_add_left (a b : Tag D) : index a ≤ index a + index b :=
  fun i => Nat.le_add_right (index a i) (index b i)

private theorem index_le_add_right (a b : Tag D) : index b ≤ index a + index b :=
  fun i => Nat.le_add_left (index b i) (index a i)

private theorem index_add_ne_zero (a b : Tag D) : index a + index b ≠ 0 := by
  intro h
  apply a.property.2
  have hh := index_le_add_left a b
  rw [h] at hh
  exact le_antisymm hh (fun i => Nat.zero_le _)

private theorem bracket_entry (x y : Model L) (c : Tag D) :
    (bracket L x y c : N.Algebra) = ∑ a : Tag D, ∑ b : Tag D,
      if index a + index b = index c then ⁅(x a : N.Algebra), (y b : N.Algebra)⁆ else 0 :=
  rfl

private theorem evaluate_apply (x : Model L) :
    evaluate L x = ∑ a : Tag D, (x a : N.Algebra) := by
  simp [evaluate, LinearMap.sum_apply]

private theorem sum_tag_pair {E : Type w} [AddCommMonoid E]
    (a b : Tag D) (v : N.Algebra)
    (hv : v ∈ L.layer (index a + index b))
    (f : (Fin r → ℕ) → N.Algebra → E) (hf : ∀ t, f t 0 = 0) :
    (∑ c : Tag D, f (index c) (if index a + index b = index c then v else 0)) =
      f (index a + index b) v := by
  let p := index a + index b
  by_cases hp : p ∈ D.indices
  · let c : Tag D := ⟨⟨p, D.totalDegree_le p hp⟩, hp, index_add_ne_zero a b⟩
    rw [Finset.sum_eq_single_of_mem c (Finset.mem_univ c)]
    · simp [show index c = p from rfl, p]
    · intro d _ hd
      have hh : p ≠ index d := fun he => hd (tag_injective he.symm)
      simp [show index a + index b = p from rfl, hh, hf]
  · have hz : v = 0 := by
      rwa [L.trivial p hp, Submodule.mem_bot] at hv
    simp [hz, hf]

private theorem eval_bracket (x y : Model L) :
    evaluate L (bracket L x y) = ⁅evaluate L x, evaluate L y⁆ := by
  simp only [evaluate_apply, bracket_entry]
  rw [sum_lie]
  simp only [lie_sum]
  conv_lhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  conv_lhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  exact sum_tag_pair a b _ (L.bracket_mem (x a).property (y b).property) (fun _ v => v)
    (by simp)

private theorem bracket_support {S T U : Set (Fin r → ℕ)} {x y : Model L}
    (hx : x ∈ supported L S) (hy : y ∈ supported L T)
    (h : ∀ a b : Tag D, index a ∈ S → index b ∈ T → index a + index b ∈ U) :
    bracket L x y ∈ supported L U := by
  rw [mem_supported] at hx hy ⊢
  intro c hc
  apply Subtype.ext
  change (bracket L x y c : N.Algebra) = 0
  rw [bracket_entry]
  apply Finset.sum_eq_zero
  intro a _
  apply Finset.sum_eq_zero
  intro b _
  by_cases hab : index a + index b = index c
  · by_cases ha : index a ∈ S
    · have hb : index b ∉ T := fun hb => hc (hab ▸ h a b ha hb)
      simp [hab, hy b hb]
    · simp [hab, hx a ha]
  · simp [hab]

private theorem tail_bracket (α β : Fin r → ℕ) {x y : Model L}
    (hx : x ∈ tail L α) (hy : y ∈ tail L β) :
    bracket L x y ∈ tail L (α + β) :=
  bracket_support hx hy fun _ _ ha hb i => Nat.add_le_add (ha i) (hb i)

private theorem degree_add (a b : Fin r → ℕ) :
    totalDegree (a + b) = totalDegree a + totalDegree b := by
  simp [totalDegree, Pi.add_apply, Finset.sum_add_distrib]

private theorem tag_degree_pos (a : Tag D) : 1 ≤ totalDegree (index a) := by
  apply Nat.one_le_iff_ne_zero.mpr
  intro h
  apply a.property.2
  have he := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => Nat.zero_le (index a i))).mp h
  exact funext fun i => he i (Finset.mem_univ i)

private theorem ordinary_bracket (i j : ℕ) {x y : Model L}
    (hx : x ∈ ordinaryTail L i) (hy : y ∈ ordinaryTail L j) :
    bracket L x y ∈ ordinaryTail L (i + j) := by
  refine bracket_support hx hy fun a b ha hb => ?_
  change max 1 i ≤ totalDegree (index a) at ha
  change max 1 j ≤ totalDegree (index b) at hb
  change max 1 (i+j) ≤ totalDegree (index a + index b)
  rw [degree_add]
  omega

private theorem top_central (α : Fin r → ℕ)
    (hmax : ∀ β ∈ D.indices, α ≤ β → α = β)
    (x : Model L) (hx : x ∈ tail L α) (y : Model L) : bracket L x y = 0 := by
  apply model_ext
  intro c
  rw [bracket_entry]
  change (∑ a : Tag D, ∑ b : Tag D, _) = 0
  apply Finset.sum_eq_zero
  intro a _
  apply Finset.sum_eq_zero
  intro b _
  by_cases h : index a + index b = index c
  · have ha : index a ∉ Set.Ici α := by
      intro ha
      have hle := index_le_add_left a b
      have hac : α = index c := hmax _ c.property.1 (ha.trans (h ▸ hle))
      apply b.property.2
      exact funext fun i => by
        have hai : α i ≤ index a i := ha i
        have hi := congrFun (h.trans hac.symm) i
        change index a i + index b i = α i at hi
        change index b i = 0
        omega
    simp [h, mem_supported.mp hx a ha]
  · simp [h]

private theorem bracket_skew (x y : Model L) : bracket L x y = -bracket L y x := by
  apply model_ext
  intro c
  change _ = -(bracket L y x c : N.Algebra)
  rw [bracket_entry, bracket_entry, Finset.sum_comm (f := fun a b : Tag D =>
    if index a + index b = index c then ⁅(x a : N.Algebra), (y b : N.Algebra)⁆ else 0)]
  simp only [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  by_cases h : index a + index b = index c
  · simp [h, add_comm (index b) (index a), lie_skew]
  · have h' : index b + index a ≠ index c := by simpa [add_comm] using h
    simp [h, h']

private theorem ite_sum {ι E : Type*} [AddCommMonoid E] (s : Finset ι)
    (p : Prop) [Decidable p] (f : ι → E) :
    (if p then ∑ a ∈ s, f a else 0) = ∑ a ∈ s, if p then f a else 0 := by
  split_ifs <;> simp

private theorem nested_bracket (x y z : Model L) (c : Tag D) :
    (bracket L x (bracket L y z) c : N.Algebra) =
    ∑ a : Tag D, ∑ b : Tag D, ∑ d : Tag D,
      if index a + (index b + index d) = index c then
        ⁅(x a : N.Algebra), ⁅(y b : N.Algebra), (z d : N.Algebra)⁆⁆ else 0 := by
  simp only [bracket_entry, lie_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [ite_sum]
  conv_lhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  conv_lhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun d _ => ?_
  exact sum_tag_pair b d _ (L.bracket_mem (y b).property (z d).property)
    (fun t v => if index a + t = index c then ⁅(x a : N.Algebra), v⁆ else 0)
    (fun t => by split_ifs <;> simp)

private theorem bracket_jacobi (x y z : Model L) :
    bracket L x (bracket L y z) = bracket L (bracket L x y) z + bracket L y (bracket L x z) := by
  rw [bracket_skew (bracket L x y) z]
  apply model_ext
  intro c
  change (bracket L x (bracket L y z) c : N.Algebra) =
    -(bracket L z (bracket L x y) c : N.Algebra) + (bracket L y (bracket L x z) c : N.Algebra)
  simp only [nested_bracket]
  conv_rhs =>
    congr
    · arg 1
      rw [Finset.sum_comm]
      enter [2, a]
      rw [Finset.sum_comm]
    · rw [Finset.sum_comm]
  simp only [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
    Finset.sum_congr rfl fun d _ => ?_
  have h₁ : index d + (index a + index b) = index a + (index b + index d) := by ac_rfl
  have h₂ : index b + (index a + index d) = index a + (index b + index d) := by ac_rfl
  rw [h₁, h₂]
  split_ifs
  · rw [leibniz_lie, lie_skew (⁅(x a : N.Algebra), (y b : N.Algebra)⁆)]
  · simp

private theorem bracket_alternating (x : Model L) : bracket L x x = 0 := by
  have h := bracket_skew x x
  apply model_ext
  intro c
  have hc := congrArg (fun y : Model L => (y c : N.Algebra)) h
  change (bracket L x x c : N.Algebra) = -(bracket L x x c : N.Algebra) at hc
  change (bracket L x x c : N.Algebra) = 0
  have hd : (2 : ℝ) • (bracket L x x c : N.Algebra) = 0 := by
    rw [two_smul]
    exact Eq.trans (congrArg ((bracket L x x c : N.Algebra) + ·) hc) (add_neg_cancel _)
  exact (smul_eq_zero.mp hd).resolve_left (by norm_num)

@[instance_reducible] private def taggedBracket (L : Filtration N D) : InvBCHSpec.RealLieBracket (Model L) where
  bracket := bracket L
  add_lie x y z := by
    apply model_ext
    intro c
    change (bracket L (x+y) z c : N.Algebra) =
      (bracket L x z c : N.Algebra) + (bracket L y z c : N.Algebra)
    simp only [bracket_entry, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    by_cases h : index a + index b = index c <;> simp [h, add_lie]
  lie_add x y z := by
    apply model_ext
    intro c
    change (bracket L x (y+z) c : N.Algebra) =
      (bracket L x y c : N.Algebra) + (bracket L x z c : N.Algebra)
    simp only [bracket_entry, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    by_cases h : index a + index b = index c <;> simp [h, lie_add]
  lie_self := bracket_alternating
  leibniz_lie := bracket_jacobi
  lie_smul t x y := by
    apply model_ext
    intro c
    change (bracket L x (t • y) c : N.Algebra) = t • (bracket L x y c : N.Algebra)
    simp only [bracket_entry, Finset.smul_sum]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    by_cases h : index a + index b = index c <;> simp [h, lie_smul]

private theorem vanishes_of_filtration {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (h : InvBCHSpec.RealLieBracket E) (k : ℕ) (W : ℕ → Submodule ℝ E)
    (hW : Antitone W) (hzero : W 0 = ⊤) (hk : W k = ⊥)
    (hbr : ∀ i (x y : E), y ∈ W i → h.bracket x y ∈ W (i+1)) :
    LowerCentralVanishes h k := by
  letI := h
  let J (i : ℕ) : LieIdeal ℝ E :=
    { W i with lie_mem := fun {x y} hy => hW (Nat.le_succ _) (hbr i x y hy) }
  have incl (i : ℕ) : LieModule.lowerCentralSeries ℝ E E i ≤ J i := by
    induction i with
    | zero =>
      intro x _
      change x ∈ W 0
      rw [hzero]
      exact Submodule.mem_top
    | succ i ih =>
      rw [LieModule.lowerCentralSeries_succ]
      exact (LieSubmodule.lie_le_iff _ _ _).mpr (fun x _ y hy => hbr i x y (ih hy))
  change LieModule.lowerCentralSeries ℝ E E k = ⊥
  apply bot_unique
  intro x hx
  have hh := incl k hx
  change x ∈ W k at hh
  rw [hk] at hh
  simpa using hh

set_option maxHeartbeats 800000 in
private theorem tagged_nilpotent (L : Filtration N D) :
    @LowerCentralVanishes (Model L) (modelNorm L) (modelNormedSpace L)
      (taggedBracket L) D.bound := by
  apply vanishes_of_filtration _ _ (fun i => ordinaryTail L (i+1))
  · intro i j hij x hx
    apply mem_supported.mpr
    intro a ha
    exact mem_supported.mp hx a (fun hb => by
      change max 1 (j+1) ≤ totalDegree (index a) at hb
      apply ha
      change max 1 (i+1) ≤ totalDegree (index a)
      omega)
  · apply top_unique
    intro x _
    apply mem_supported.mpr
    intro a ha
    exact (ha (tag_degree_pos a)).elim
  · apply bot_unique
    intro x hx
    have hzero : x = 0 := by
      funext a
      apply mem_supported.mp hx
      intro ha
      have hbd := a.val.property
      change totalDegree (index a) ≤ D.bound at hbd
      change max 1 (D.bound + 1) ≤ totalDegree (index a) at ha
      omega
    exact (Submodule.mem_bot ℝ).mpr hzero
  · intro i x y hy
    change bracket L x y ∈ ordinaryTail L (i+1+1)
    rw [show i + 1 + 1 = 1 + (i+1) by omega]
    have hx : x ∈ ordinaryTail L 1 :=
      mem_supported.mpr fun a ha => (ha (tag_degree_pos a)).elim
    exact ordinary_bracket 1 (i+1) hx hy

theorem algebra : algebraStatement.{u,v} := by
  intro N r D L
  refine ⟨taggedBracket L, fun _ _ => rfl, tagged_nilpotent L, eval_bracket,
    fun a b _ _ => tail_bracket a b, fun i j _ _ => ordinary_bracket i j, ?_⟩
  exact fun a _ ha x hx y => top_central a ha x hx y

theorem projection : projectionStatement.{u,v} := by
  intro N r D L
  constructor
  · intro S x y
    apply model_ext
    intro c
    rw [project_apply, project_apply]
    by_cases hc : index c ∈ (S : Set (Fin r → ℕ))
    · rw [ite_eq_left hc, ite_eq_left hc, bracket_entry, bracket_entry]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      by_cases h : index a + index b = index c
      · have ha := S.lower (h ▸ index_le_add_left a b) hc
        have hb := S.lower (h ▸ index_le_add_right a b) hc
        simp [h, project_apply, show index a ∈ (S : Set _) from ha,
          show index b ∈ (S : Set _) from hb]
      · simp [h]
    · rw [ite_eq_right hc, ite_eq_right hc]
  · intro m S cover x y h
    funext a
    obtain ⟨j, hj⟩ := cover (index a) a.property.1 a.property.2
    simpa [project_apply, hj] using congrFun (congrFun h j) a

private theorem monomial_zero_input {a : Fin r → ℕ} (ha : a ≠ 0) :
    monomial a 0 = 0 := by
  obtain ⟨i, hi⟩ : ∃ i, a i ≠ 0 := by
    by_contra! h
    exact ha (funext h)
  exact Finset.prod_eq_zero (Finset.mem_univ i) (zero_pow hi)

private theorem coefficient_off_indices (p : Trajectory L) (a : MultiIndex r D.bound)
    (ha : a.val ∉ D.indices) : p.coefficient a = 0 := by
  have h := p.mem_layer a
  rw [L.trivial a.val ha] at h
  simpa using h

private theorem coefficient_zero_index (p : Trajectory L) (hp : p.logPolynomial 0 = 0) :
    p.coefficient ⟨0, by simp [totalDegree]⟩ = 0 := by
  let z : MultiIndex r D.bound := ⟨0, by simp [totalDegree]⟩
  rw [Trajectory.logPolynomial, Finset.sum_eq_single_of_mem z (Finset.mem_univ z)] at hp
  · simpa [z, monomial] using hp
  · intro a _ ha
    have h : a.val ≠ 0 := fun hh => ha (Subtype.ext hh)
    simp [monomial_zero_input h]

private theorem eval_project_lift (p : Trajectory L) (hp : p.logPolynomial 0 = 0)
    (S : Set (Fin r → ℕ)) (x : Fin r → ℝ) :
    evaluate L (project L S (lift p x)) =
      ∑ a : MultiIndex r D.bound,
        if a.val ∈ S then monomial a.val x • p.coefficient a else 0 := by
  rw [evaluate_apply]
  let f (a : MultiIndex r D.bound) :=
    if a.val ∈ S then monomial a.val x • p.coefficient a else 0
  change _ = ∑ a, f a
  calc
    _ = ∑ a : Tag D, f a.val := by
      refine Finset.sum_congr rfl fun a _ => ?_
      by_cases h : index a ∈ S <;> simp [project_apply, lift, f, index, h]
    _ = ∑ a ∈ Finset.univ.filter (fun a : MultiIndex r D.bound =>
        a.val ∈ D.indices ∧ a.val ≠ 0), f a := by
      symm
      exact Finset.sum_subtype _ (by simp) f
    _ = _ := by
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro a _ ha
      have hs : p.coefficient a = 0 := by
        by_cases h : a.val ∈ D.indices
        · have hz : a.val = 0 := by simpa [h] using ha
          have he : a = ⟨0, by simp [totalDegree]⟩ := Subtype.ext hz
          rw [he, coefficient_zero_index p hp]
        · exact coefficient_off_indices p a h
      simp [f, hs]

theorem trajectory : trajectoryStatement.{u,v} := by
  intro N r D L p hp
  constructor
  · have he := eval_project_lift p hp Set.univ
    intro x
    have hid : project L Set.univ (lift p x) = lift p x := by
      funext a
      simp [project_apply]
    simpa [hid, Trajectory.logPolynomial] using he x
  · intro S x
    exact eval_project_lift p hp S x

private theorem controlled_adapted_tail {k d : ℕ} {M : FilteredNilmanifold N k}
    (B : AdaptedIntegralBasis M d) {A : ℝ} {C : ℕ}
    (hd : InvSizeSpec.ControlledCount A C d) (j : ℕ) :
    InvSizeSpec.ControlledSubspace A C
      ((basisTail (fun l => B.basis l) j).map B.basis.equivFun.toLinearMap) := by
  let I := {l : Fin d // j ≤ l.val}
  letI : Fintype I := Fintype.ofFinite I
  let m := Fintype.card I
  let e := (Fintype.equivFin I).symm
  let idx (t : Fin m) : Fin d := (e t).val
  have hi : Function.Injective idx := Subtype.val_injective.comp e.injective
  let Qm : Matrix (Fin d) (Fin m) ℚ := fun l t => if idx t = l then 1 else 0
  have he : (fun t l => (Qm l t : ℝ)) = fun t => B.basis.equivFun (B.basis (idx t)) := by
    funext t l
    simp [Qm, Module.Basis.equivFun_self, apply_ite]
  have hQ : 1 ≤ InvSizeSpec.Q A C := by
    unfold InvSizeSpec.Q
    rw [← Real.exp_zero, Real.exp_le_exp]
    exact (Nat.cast_nonneg d).trans hd
  refine ⟨m, Qm, hd, (Nat.cast_le.mpr ?_).trans hd, ?_, ?_, ?_⟩
  · simpa using Fintype.card_le_of_injective idx hi
  · intro l t
    by_cases h : idx t = l <;> simpa [Qm, h, InvSizeSpec.rationalHeight] using hQ
  · rw [he]
    exact (B.basis.linearIndependent.comp idx hi).map' _
      (LinearMap.ker_eq_bot.mpr B.basis.equivFun.injective)
  · rw [he, basisTail, Submodule.map_span, Set.image_image]
    congr 1
    ext x
    constructor
    · rintro ⟨t, rfl⟩
      exact ⟨idx t, (e t).property, rfl⟩
    · rintro ⟨l, hl, rfl⟩
      exact ⟨e.symm ⟨l, hl⟩, by simp [idx]⟩

theorem ordinary : ordinaryStatement.{u,v} := by
  intro N k r d M B A C hB hd
  obtain ⟨F, hF⟩ := Bch.logarithmFiltration N k M.toFilteredLieGroup
  let L : Filtration N (totalDegreeSet r k) :=
    { layer := fun a => (F.layer (totalDegree a)).toSubmodule
      layer_zero := by
        have he : totalDegree (0 : Fin r → ℕ) = 0 := by simp [totalDegree]
        simp [he, F.layer_zero]
      decreasing := fun a b h =>
        F.decreasing (Finset.sum_le_sum fun i _ => h i)
      trivial := fun a ha => by
        have hh : k < totalDegree a := Nat.lt_of_not_ge ha
        simp [F.trivial _ hh]
      bracket_mem := fun {a b x y} hx hy => by
        change ⁅x, y⁆ ∈ F.layer (totalDegree (a+b))
        rw [degree_add]
        exact F.bracket_mem _ _ hx hy }
  refine ⟨L, ⟨hd, hB, ?_⟩, fun a => (hF (totalDegree a)).1, ?_⟩
  · intro a ha
    obtain ⟨j, _, hj⟩ := B.adapted_tail (totalDegree a)
    have he : L.layer a = basisTail (fun l => B.basis l) j :=
      SetLike.coe_injective ((hF _).1.trans hj)
    rw [he]
    exact controlled_adapted_tail B hd j
  · intro p
    let P : Trajectory L :=
      ⟨p.coefficient, fun a => by
        change p.coefficient a ∈ (F.layer (totalDegree a.val) : Set N.Algebra)
        rw [(hF _).1]
        exact p.mem_layer a⟩
    exact ⟨P, fun _ => rfl, fun _ => rfl⟩

open InvSizeSpec RationalOpsSpec

open private ceil_q q_le_q from MathGenome.Internal.LocalUniformity.LocalUniformity2026.InvMulti

private theorem layerBasis {k d : ℕ} {M : FilteredNilmanifold N k}
    (B : AdaptedIntegralBasis M d) {A : ℝ} {C : ℕ} (a : Tag D)
    (h : ControlledSubspace A C ((L.layer (index a)).map B.basis.equivFun.toLinearMap)) :
    ∃ (m : ℕ) (b : Module.Basis (Fin m) ℝ (L.layer (index a)))
      (R : Matrix (Fin d) (Fin m) ℚ), m ≤ d ∧
      (∀ l j, (height (R l j) : ℝ) ≤ Q A C) ∧
      ∀ j l, B.basis.repr (b j : N.Algebra) l = (R l j : ℝ) := by
  obtain ⟨m, R, _, _, hR, hlin, hspan⟩ := h
  let W := L.layer (index a)
  let inc : W →ₗ[ℝ] (Fin d → ℝ) := B.basis.equivFun.toLinearMap.comp W.subtype
  have hinj : Function.Injective inc := B.basis.equivFun.injective.comp Subtype.val_injective
  have hinc : LinearMap.range inc = W.map B.basis.equivFun.toLinearMap := by
    ext z
    constructor
    · rintro ⟨y, rfl⟩
      exact ⟨y, y.property, rfl⟩
    · rintro ⟨y, hy, rfl⟩
      exact ⟨⟨y, hy⟩, rfl⟩
  let e : W ≃ₗ[ℝ] W.map B.basis.equivFun.toLinearMap :=
    LinearEquiv.ofInjective inc hinj |>.trans (LinearEquiv.ofEq _ _ hinc)
  let b₀ := Module.Basis.span hlin
  let b := b₀.map ((LinearEquiv.ofEq _ _ hspan).trans e.symm)
  have hdim : m ≤ d := by
    simpa using hlin.fintype_card_le_finrank
  refine ⟨m, b, R, hdim, fun l j => hR l j, ?_⟩
  intro j l
  have he : (e (b j) : Fin d → ℝ) = fun l => (R l j : ℝ) := by
    simp only [b, Module.Basis.map_apply, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply,
      b₀, Module.Basis.span_apply]
    rfl
  exact congrFun he l

private theorem tag_count (D : DegreeSet r) (K : ℕ) (hK : D.bound ≤ K) :
    Fintype.card (Tag D) ≤ (K+1)^r := by
  let f (a : Tag D) (j : Fin r) : Fin (K+1) := ⟨index a j, by
    have hl : index a j ≤ totalDegree (index a) :=
      Finset.single_le_sum (fun i _ => Nat.zero_le (index a i)) (Finset.mem_univ j)
    exact Nat.lt_succ_of_le (hl.trans (a.val.property.trans hK))⟩
  have hf : Function.Injective f := fun a b h =>
    tag_injective (funext fun j => congrArg Fin.val (congrFun h j))
  simpa using Fintype.card_le_of_injective f hf

private theorem bracket_ambient_repr {k d : ℕ} {M : FilteredNilmanifold N k}
    (B : AdaptedIntegralBasis M d) (X Y : N.Algebra) (l : Fin d) :
    B.basis.repr ⁅X,Y⁆ l =
      ∑ i, ∑ j, B.basis.repr X i * B.basis.repr Y j *
        B.basis.repr ⁅B.basis i, B.basis j⁆ l := by
  conv_lhs =>
    rw [← B.basis.sum_repr X, ← B.basis.sum_repr Y]
  simp only [sum_lie, lie_sum, smul_lie, lie_smul, Finset.smul_sum, map_sum, map_smul,
    Finsupp.finsetSum_apply, Finsupp.smul_apply, smul_eq_mul, mul_assoc]
  rw [Finset.sum_comm]
  congr 1
  funext i
  congr 1
  funext j
  ring

private theorem coordinates_leftInverse {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F] {d m : ℕ}
    (b : Module.Basis (Fin d) ℝ F) (c : Module.Basis (Fin m) ℝ E)
    (j : E →ₗ[ℝ] F) (hj : Function.Injective j) (R : Matrix (Fin d) (Fin m) ℚ)
    (hR : ∀ i l, b.repr (j (c i)) l = (R l i : ℝ))
    (H : ℕ) (hH : 1 ≤ H) (hb : MatrixBounded H R) :
    ∃ S : Matrix (Fin m) (Fin d) ℚ,
      MatrixBounded (inverseBound m H) S ∧
      ∀ z i, c.repr z i = ∑ l, (S i l : ℝ) * b.repr (j z) l := by
  obtain ⟨S, hS, hRSR, _⟩ := RationalOps.section R H hH hb
  rw [Fintype.card_fin] at hS
  let cast := Rat.castHom ℝ
  let RR := R.map cast
  let SS := S.map cast
  have hEq : RR * SS * RR = RR := by
    simpa only [Matrix.map_mul] using congrArg (Matrix.map · cast) hRSR
  have hRR : RR = LinearMap.toMatrix c b j := by
    ext l i
    rw [LinearMap.toMatrix_apply, hR]
    rfl
  let p := Matrix.toLin b c SS
  have hp : Function.LeftInverse p j := by
    have he : j.comp (p.comp j) = j := by
      apply (LinearMap.toMatrix c b).injective
      rw [LinearMap.toMatrix_comp c c b, LinearMap.toMatrix_comp c b c, ← hRR]
      change RR * (LinearMap.toMatrix b c (Matrix.toLin b c SS) * RR) = RR
      rw [LinearMap.toMatrix_toLin, ← Matrix.mul_assoc, hEq]
    intro z
    exact hj (LinearMap.congr_fun he z)
  refine ⟨S, hS, fun z i => ?_⟩
  conv_lhs => rw [← hp z]
  have hmat : (LinearMap.toMatrix b c) p = SS := LinearMap.toMatrix_toLin b c SS
  have hentry (l) : c.repr (p (b l)) i = (S i l : ℝ) := by
    rw [← LinearMap.toMatrix_apply, hmat]
    rfl
  conv_lhs => rw [← b.sum_repr (j z)]
  simp only [map_sum, map_smul, Finsupp.finsetSum_apply, Finsupp.smul_apply, hentry,
    smul_eq_mul, mul_comm]

private theorem budget_step (d H i : ℕ) (hH : 1 ≤ H) :
    iteratedBudget d H i ≤ iteratedBudget d H (i+1) :=
  (RationalOps.iteratedGrowth d H i 0 hH (Nat.zero_le _)).1.1

private theorem budget_le (d H : ℕ) (hH : 1 ≤ H) : Monotone (iteratedBudget d H) :=
  monotone_nat_of_le_succ (fun i => budget_step d H i hH)

private theorem budget_start (d H : ℕ) (_hH : 1 ≤ H) : H ≤ iteratedBudget d H 0 := by
  simp [iteratedBudget]
  exact Nat.le_mul_of_pos_left _ (by omega)

private theorem height_mul_next {d H i : ℕ} (hH : 1 ≤ H) (hD : 1 ≤ d)
    (x y : ℚ) (hx : height x ≤ iteratedBudget d H i) (hy : height y ≤ iteratedBudget d H i) :
    height (x*y) ≤ iteratedBudget d H (i+1) := by
  have h := (RationalOps.iteratedGrowth d H i 1 hH hD).1.2.2.1
  exact (RationalOps.arithmetic _ _).1.trans ((Nat.mul_le_mul hx hy).trans
    (by simpa [sumBound] using h))

private theorem height_sum_next {d H i n : ℕ} (hH : 1 ≤ H) (hn : n ≤ d)
    (f : Fin n → ℚ) (hf : ∀ j, height (f j) ≤ iteratedBudget d H i) :
    height (∑ j, f j) ≤ iteratedBudget d H (i+1) := by
  let U := iteratedBudget d H i
  have hU : 1 ≤ U := hH.trans ((budget_start d H hH).trans
    (budget_le d H hH (Nat.zero_le i)))
  have hUU : U ≤ U * U := Nat.le_mul_of_pos_left _ (by omega)
  have h := (RationalOps.sumProduct f (U*U) (Nat.mul_pos hU hU) (fun j =>
    (hf j).trans hUU)).1
  rw [Fintype.card_fin] at h
  exact h.trans (RationalOps.iteratedGrowth d H i n hH hn).1.2.2.1

set_option maxHeartbeats 1000000 in
theorem basis : basisStatement.{u,v} := by
  intro r K C
  obtain ⟨E, hE⟩ := Grids.budget.2.2 6 (C+1) (C+1)
  let J := (K+1)^r
  refine ⟨max (J+C) E, ?_⟩
  intro N D k d M B L A hA hK hL
  obtain ⟨hd, hB, hLs⟩ := hL
  choose m b R hm hR hrepr using fun a : Tag D => layerBasis B a (hLs _ a.property.1)
  let Bc : ComponentBases L := ⟨m,b⟩
  let H := ⌈Q A C⌉₊
  have hH : 1 ≤ H := (ceil_q hA C).1
  let U := iteratedBudget (d+1) H
  have hU : Monotone U := budget_le _ _ hH
  have hHU : H ≤ U 0 := budget_start _ _ hH
  have hRU (a : Tag D) (l : Fin d) (j : Fin (m a)) : height (R a l j) ≤ U 0 := by
    apply le_trans _ hHU
    exact_mod_cast (hR a l j).trans (Nat.le_ceil (Q A C))
  have hd' : ((d+1 : ℕ) : ℝ) ≤ A^(C+1) := by
    push_cast
    rw [pow_succ]
    have hp : 1 ≤ A^C := one_le_pow₀ (by linarith)
    have hmul := mul_le_mul_of_nonneg_left hA (show 0 ≤ A^C by positivity)
    unfold ControlledCount power at hd
    nlinarith
  have hQC : (U 6 : ℝ) ≤ Q A E := hE A (d+1) H hA hH hd' (ceil_q hA C).2
  have hAE : Q A E ≤ Q A (max (J+C) E) := q_le_q hA (le_max_right _ _)
  refine ⟨Bc, ?_, ?_, ?_⟩
  · have hcnt : Fintype.card (Tag D) ≤ J := tag_count D K hK
    have hsum : (∑ a : Tag D, m a) ≤ J*d := by
      calc
        _ ≤ ∑ _a : Tag D, d := Finset.sum_le_sum fun a _ => hm a
        _ = Fintype.card (Tag D) * d := by simp
        _ ≤ J*d := Nat.mul_le_mul_right _ hcnt
    have hJ : (J : ℝ) ≤ A^J := by
      have h2 : (J : ℝ) ≤ (2 : ℝ)^J := by exact_mod_cast (Nat.lt_two_pow_self (n := J)).le
      exact h2.trans (pow_le_pow_left₀ (by norm_num) hA _)
    have hs : (((∑ a : Tag D, m a) : ℕ) : ℝ) ≤ (J : ℝ) * d := by exact_mod_cast hsum
    unfold ControlledCount power at *
    refine hs.trans ((mul_le_mul hJ hd (Nat.cast_nonneg _) (by positivity)).trans ?_)
    rw [← pow_add]
    exact pow_le_pow_right₀ (by linarith) (le_max_left _ _)
  · intro a i j
    refine ⟨R a j i, (hrepr a i j).symm, ?_⟩
    exact (hR a j i).trans (q_le_q hA (by omega))
  · intro a b' c i j l hab
    let z : L.layer (index c) := ⟨⁅(b a i : N.Algebra), (b b' j : N.Algebra)⁆,
      hab ▸ L.bracket_mem (b a i).property (b b' j).property⟩
    have hbR : MatrixBounded (U 0) (R c) := hRU c
    have hU0 : 1 ≤ U 0 := hH.trans hHU
    obtain ⟨S, hS, hc⟩ := coordinates_leftInverse B.basis (b c)
      (L.layer (index c)).subtype Subtype.val_injective (R c) (hrepr c) (U 0) hU0 hbR
    have hS' : ∀ i j, height (S i j) ≤ U 1 := fun i j =>
      (hS i j).trans ((RationalOps.iteratedGrowth (d+1) H 0 (m c) hH
        ((hm c).trans (Nat.le_succ _))).1.2.2.2.2.1)
    choose Rb hRb hRbq using hB
    let V (p t : Fin d) (s : Fin d) := R a p i * R b' t j * Rb p t s
    have hV (p t s : Fin d) : height (V p t s) ≤ U 2 := by
      have ht : height (Rb p t s) ≤ U 0 := hHU.trans' (by
        exact_mod_cast (hRbq p t s).trans (Nat.le_ceil (Q A C)))
      exact height_mul_next hH (Nat.succ_pos _) _ _
        (height_mul_next hH (Nat.succ_pos _) _ _ (hRU a p i) (hRU b' t j))
        (ht.trans (hU (by omega)))
    let T (s : Fin d) := ∑ p, ∑ t, V p t s
    have hT (s : Fin d) : height (T s) ≤ U 4 :=
      height_sum_next hH (Nat.le_succ _) _ (fun p =>
        height_sum_next hH (Nat.le_succ _) _ (fun t => hV p t s))
    have hTC (s : Fin d) : (T s : ℝ) = B.basis.repr (z : N.Algebra) s := by
      change _ = B.basis.repr ⁅(b a i : N.Algebra), (b b' j : N.Algebra)⁆ s
      rw [bracket_ambient_repr]
      push_cast [T, V]
      simp [hrepr, hRb]
    refine ⟨∑ s, S l s * T s, ?_, ?_⟩
    · change _ = (b c).repr z l
      push_cast
      simp only [hc z l, hTC]
      rfl
    · have hh : height (∑ s, S l s * T s) ≤ U 6 :=
        height_sum_next hH (Nat.le_succ _) _ fun s =>
          height_mul_next hH (Nat.succ_pos _) _ _ ((hS' l s).trans (hU (by omega))) (hT s)
      exact (Nat.cast_le.mpr hh).trans (hQC.trans hAE)

theorem frequency : frequencyStatement.{u,v,w} := by
  intro N k l M G Y e a U T ι η F p he hΓ hp hi hU hF
  refine ⟨hU, ?_, ?_⟩
  · intro z hz
    apply hF.2.1
    rw [hi, ← he]
    exact hΓ _ hz
  · intro z x
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
    change F (p (QuotientGroup.mk (G.exp (z : G.Algebra) * g))) =
      additivePhase (η (ι z)) * F (p (QuotientGroup.mk g))
    rw [hp, hp, map_mul, he, ← hi]
    exact hF.2.2 (ι z) (QuotientGroup.mk (e g))

theorem project_mem_supported (S : Set (Fin r → ℕ)) (x : Model L) :
    project L S x ∈ supported L S :=
  mem_supported.mpr fun a ha => by simp [project_apply, ha]

theorem project_of_supported {S : Set (Fin r → ℕ)} {x : Model L} (hx : x ∈ supported L S) :
    project L S x = x := by
  funext a
  by_cases h : index a ∈ S
  · simp [project_apply, h]
  · simp [project_apply, h, mem_supported.mp hx a h]

theorem grid_intersection (b : ComponentBases L) (q : ℕ) {m : ℕ}
    (S : Fin m → LowerSet (Fin r → ℕ))
    (cover : ∀ α ∈ D.indices, α ≠ 0 → ∃ j, α ∈ S j) (x : Model L) :
    x ∈ grid b q ↔ ∀ j, project L (S j : Set _) x ∈ grid b q := by
  constructor
  · intro hx j a i
    by_cases ha : index a ∈ (S j : Set (Fin r → ℕ))
    · simpa [project_apply, ha] using hx a i
    · exact ⟨0, by simp [project_apply, ha]⟩
  · intro hx a i
    obtain ⟨j, hj⟩ := cover (index a) a.property.1 a.property.2
    change index a ∈ (S j : Set (Fin r → ℕ)) at hj
    simpa [project_apply, hj] using hx j a i

def restriction (S : Set (Fin r → ℕ)) : Model L →ₗ[ℝ] supported L S :=
  (project L S).codRestrict _ (project_mem_supported S)

theorem restriction_surjective (S : Set (Fin r → ℕ)) :
    Function.Surjective (restriction (L := L) S) := by
  intro x
  exact ⟨x.val, Subtype.ext (project_of_supported x.property)⟩

private theorem restriction_coe (S : Set (Fin r → ℕ)) (x : Model L) :
    ((restriction S x : supported L S) : Model L) = project L S x :=
  rfl

private abbrev Selected (D : DegreeSet r) (S : Set (Fin r → ℕ)) :=
  {a : Tag D // index a ∈ S}

private noncomputable instance selectedFintype (S : Set (Fin r → ℕ)) :
    Fintype (Selected D S) := Fintype.ofFinite _

private abbrev ComponentIndex (b : ComponentBases L) (S : Set (Fin r → ℕ)) :=
  Σ a : Selected D S, Fin (b.dim a.val)

private def packedCoordinates (b : ComponentBases L) (S : Set (Fin r → ℕ)) :
    supported L S ≃ₗ[ℝ] (ComponentIndex b S → ℝ) where
  toFun x j := (b.basis j.1.val).repr (x.val j.1.val) j.2
  invFun y := ⟨fun a => if h : index a ∈ S then
    (b.basis a).equivFun.symm (fun i => y ⟨⟨a,h⟩, i⟩) else 0,
    mem_supported.mpr fun a ha => by simp [ha]⟩
  left_inv x := by
    apply Subtype.ext
    funext a
    by_cases ha : index a ∈ S
    · change (if h : index a ∈ S then (b.basis a).equivFun.symm
          (fun i => (b.basis a).repr (x.val a) i) else 0) = x.val a
      rw [dite_eq_left ha, ← Module.Basis.equivFun_apply, LinearEquiv.symm_apply_apply]
    · simpa [ha] using (mem_supported.mp x.property a ha).symm
  right_inv y := by
    funext j
    change (b.basis j.1.val).repr
      (if h : index j.1.val ∈ S then
        (b.basis j.1.val).equivFun.symm (fun i => y ⟨⟨j.1.val,h⟩, i⟩) else 0) j.2 = _
    rw [dite_eq_left j.1.property, ← Module.Basis.equivFun_apply, LinearEquiv.apply_symm_apply]
  map_add' x y := by
    funext j
    change (b.basis j.1.val).repr (x.val j.1.val + y.val j.1.val) j.2 =
      (b.basis j.1.val).repr (x.val j.1.val) j.2 + (b.basis j.1.val).repr (y.val j.1.val) j.2
    rw [map_add, Finsupp.add_apply]
  map_smul' t x := by
    funext j
    change (b.basis j.1.val).repr (t • x.val j.1.val) j.2 =
      t * (b.basis j.1.val).repr (x.val j.1.val) j.2
    simp

def packedBasis (b : ComponentBases L) (S : Set (Fin r → ℕ)) :
    Module.Basis (ComponentIndex b S) ℝ (supported L S) :=
  Module.Basis.ofEquivFun (packedCoordinates b S)

private theorem packed_repr (b : ComponentBases L) (S : Set (Fin r → ℕ))
    (x : supported L S) (j : ComponentIndex b S) :
    (packedBasis b S).repr x j = (b.basis j.1.val).repr (x.val j.1.val) j.2 :=
  Module.Basis.ofEquivFun_repr_apply _ _ _

theorem packed_grid_iff (b : ComponentBases L) (S : Set (Fin r → ℕ)) (q : ℕ)
    (x : supported L S) :
    (x.val : Model L) ∈ grid b q ↔
      ∀ j, ∃ z : ℤ, (packedBasis b S).repr x j = (q : ℝ) * (z : ℝ) := by
  constructor
  · intro hx j
    rw [packed_repr]
    exact hx j.1.val j.2
  · intro hx a i
    by_cases ha : index a ∈ S
    · exact hx ⟨⟨a,ha⟩,i⟩
    · exact ⟨0, by simp [mem_supported.mp x.property a ha]⟩

theorem packed_card (b : ComponentBases L) (S : Set (Fin r → ℕ)) :
    Fintype.card (ComponentIndex b S) ≤ ∑ a : Tag D, b.dim a := by
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin]
  rw [← Finset.sum_subtype (Finset.univ.filter (fun a : Tag D => index a ∈ S)) (by simp)
    b.dim]
  exact Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)


open scoped Manifold ContDiff

private theorem lowerCentral_cutoff (N : NilpotentLieGroup.{u,v}) (s : ℕ)
    (h : N.lowerCentral (s+1) = ⊥) :
    LieModule.lowerCentralSeries ℝ N.Algebra N.Algebra s = ⊥ := by
  simpa [NilpotentLieGroup.lowerCentral] using h

/-- The homomorphism of the exponential groups associated to a Lie homomorphism. -/
def exponentialMap {P : NilpotentLieGroup.{w,vP}} (s t : ℕ)
    (hN : N.lowerCentral (s+1) = ⊥) (hP : P.lowerCentral (t+1) = ⊥)
    (a : N.Algebra →ₗ⁅ℝ⁆ P.Algebra) : N.G →* P.G := by
  let f := fun g => P.exp (a (N.log g))
  have hmul (g h) : f (g*h) = f g * f h := by
    change P.exp (a (N.log (g*h))) = _
    rw [Bch.coordinateLaw N s hN, BchPolynomial.naturality s t
      (lowerCentral_cutoff N s hN) (lowerCentral_cutoff P t hP) a,
      BchPolynomial.exponential P t hP]
  refine { toFun := f, map_mul' := hmul, map_one' := ?_ }
  apply mul_left_cancel (a := f 1)
  simpa only [one_mul, mul_one] using (hmul 1 1).symm

theorem exponentialMap_exp {P : NilpotentLieGroup.{w,vP}} (s t : ℕ)
    (hN : N.lowerCentral (s+1) = ⊥) (hP : P.lowerCentral (t+1) = ⊥)
    (a : N.Algebra →ₗ⁅ℝ⁆ P.Algebra) (x : N.Algebra) :
    exponentialMap s t hN hP a (N.exp x) = P.exp (a x) := by
  change P.exp (a (N.log (N.exp x))) = P.exp (a x)
  rw [(Bch.diffeomorphism N).1 x]

theorem exponentialMap_continuous {P : NilpotentLieGroup.{w,vP}} (s t : ℕ)
    (hN : N.lowerCentral (s+1) = ⊥) (hP : P.lowerCentral (t+1) = ⊥)
    (a : N.Algebra →ₗ⁅ℝ⁆ P.Algebra) :
    Continuous (exponentialMap s t hN hP a) := by
  let a' : N.Model →ₗ[ℝ] P.Model := a.toLinearMap
  change Continuous (P.exp ∘ a' ∘ N.log)
  exact (Bch.diffeomorphism P).2.2.1.continuous.comp
    (a'.continuous_of_finiteDimensional.comp (Bch.diffeomorphism N).2.2.2.continuous)

/-- Transport the covering grid identity through exponential coordinate bijections. -/
theorem lattice_intersection_of_coordinates {m : ℕ} {b : ComponentBases L} {q : ℕ}
    (S : Fin m → LowerSet (Fin r → ℕ))
    (cover : ∀ α ∈ D.indices, α ≠ 0 → ∃ j, α ∈ S j)
    {G : Type w} {P : Fin m → Type w}
    (e : supported L Set.univ ≃ G)
    (p : ∀ j, supported L (S j : Set (Fin r → ℕ)) ≃ P j)
    (f : ∀ j, G → P j)
    (Γ : Set G) (Λ : ∀ j, Set (P j))
    (hΓ : ∀ x, e x ∈ Γ ↔ x.val ∈ grid b q)
    (hΛ : ∀ j (y : supported L (S j : Set (Fin r → ℕ))), p j y ∈ Λ j ↔ y.val ∈ grid b q)
    (hf : ∀ j (x : supported L Set.univ), ∃ y : supported L (S j : Set (Fin r → ℕ)),
      y.val = project L (S j : Set _) x.val ∧ f j (e x) = p j y) :
    Function.Injective (fun (g : G) (j : Fin m) => f j g) ∧
      ∀ g : G, g ∈ Γ ↔ ∀ j, f j g ∈ Λ j := by
  constructor
  · intro g h hgh
    obtain ⟨x, rfl⟩ := e.surjective g
    obtain ⟨y, rfl⟩ := e.surjective h
    apply congrArg e
    apply Subtype.ext
    apply (projection (N := N) L).2 m S cover
    funext j
    obtain ⟨u, hu, hfu⟩ := hf j x
    obtain ⟨v, hv, hfv⟩ := hf j y
    have h : f j (e x) = f j (e y) := congrFun hgh j
    rw [hfu, hfv] at h
    exact hu.symm.trans ((congrArg Subtype.val ((p j).injective h)).trans hv)
  · intro g
    obtain ⟨x, rfl⟩ := e.surjective g
    rw [hΓ, grid_intersection b q S cover]
    apply forall_congr'
    intro j
    obtain ⟨y, hy, hfy⟩ := hf j x
    rw [hfy, hΛ, hy]


@[instance_reducible] private def descendedLieBracket {E : Type u} {F : Type w} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (h : InvBCHSpec.RealLieBracket E)
    (p : E →ₗ[ℝ] F) (hp : Function.Surjective p)
    (b : F → F → F) (hb : ∀ x y, p (h.bracket x y) = b (p x) (p y)) :
    InvBCHSpec.RealLieBracket F where
  bracket := b
  add_lie x y z := by
    obtain ⟨x, rfl⟩ := hp x
    obtain ⟨y, rfl⟩ := hp y
    obtain ⟨z, rfl⟩ := hp z
    rw [← map_add, ← hb, ← hb, ← hb, h.add_lie, map_add]
  lie_add x y z := by
    obtain ⟨x, rfl⟩ := hp x
    obtain ⟨y, rfl⟩ := hp y
    obtain ⟨z, rfl⟩ := hp z
    rw [← map_add, ← hb, ← hb, ← hb, h.lie_add, map_add]
  lie_self x := by
    obtain ⟨x, rfl⟩ := hp x
    rw [← hb, h.lie_self, map_zero]
  leibniz_lie x y z := by
    obtain ⟨x, rfl⟩ := hp x
    obtain ⟨y, rfl⟩ := hp y
    obtain ⟨z, rfl⟩ := hp z
    simp only [← hb]
    rw [h.leibniz_lie, map_add]
  lie_smul t x y := by
    obtain ⟨x, rfl⟩ := hp x
    obtain ⟨y, rfl⟩ := hp y
    rw [← map_smul, ← hb, ← hb, h.lie_smul, map_smul]

private theorem descended_nilpotent {E : Type u} {F : Type w} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (h : InvBCHSpec.RealLieBracket E)
    (p : E →ₗ[ℝ] F) (hp : Function.Surjective p)
    (b : F → F → F) (hb : ∀ x y, p (h.bracket x y) = b (p x) (p y)) (k : ℕ)
    (hc : LowerCentralVanishes h k) : LowerCentralVanishes (descendedLieBracket h p hp b hb) k := by
  letI := h
  letI := descendedLieBracket h p hp b hb
  let f : E →ₗ⁅ℝ⁆ F :=
    { p with map_lie' := fun {x y} => show p (h.bracket x y) = b (p x) (p y) from hb x y }
  change LieModule.lowerCentralSeries ℝ F F k = ⊥
  have hf : Function.Surjective f := hp
  rw [← LieIdeal.lowerCentralSeries_map_eq k (f := f) hf, hc]
  exact LieIdeal.map_eq_bot_iff.mpr bot_le

private def restrictedRawBracket (S : Set (Fin r → ℕ))
    (x y : supported L S) : supported L S :=
  restriction (L := L) S (bracket L x.val y.val)

private theorem restrictedRawBracket_coe (S : Set (Fin r → ℕ)) (x y : supported L S) :
    (restrictedRawBracket (L := L) S x y).val = project L S (bracket L x.val y.val) := rfl

private theorem restrictBracket_commutes (S : LowerSet (Fin r → ℕ)) (x y : Model L) :
    let T : Set (Fin r → ℕ) := ↑S
    restriction (L := L) T (bracket L x y) =
      restrictedRawBracket (L := L) T (restriction (L := L) T x) (restriction (L := L) T y) :=
  Subtype.ext ((projection (N := N) L).1 S x y)

private def coordinateBracket (b : ComponentBases L) (S : Set (Fin r → ℕ))
    (x y : ComponentIndex b S → ℝ) : ComponentIndex b S → ℝ :=
  let c := packedCoordinates b S
  c (restrictedRawBracket (L := L) S (c.symm x) (c.symm y))

private theorem coordinateBracket_comp (b : ComponentBases L)
    (S : LowerSet (Fin r → ℕ)) (x y : Model L) :
    let T : Set (Fin r → ℕ) := ↑S
    let p := (packedCoordinates b T).toLinearMap.comp (restriction (L := L) T)
    p (bracket L x y) = coordinateBracket b T (p x) (p y) := by
  intro T p
  change (packedCoordinates b T) (restriction (L := L) T (bracket L x y)) = _
  rw [restrictBracket_commutes S x y]
  simp [coordinateBracket, p, T]

@[instance_reducible] private def coordinateLieBracket (b : ComponentBases L)
    (S : LowerSet (Fin r → ℕ)) :
    InvBCHSpec.RealLieBracket (ComponentIndex b (S : Set (Fin r → ℕ)) → ℝ) :=
  let T : Set (Fin r → ℕ) := ↑S
  let c := packedCoordinates b T
  @descendedLieBracket (Model L) (ComponentIndex b T → ℝ)
    (modelNorm L) (modelNormedSpace L) _ _ (taggedBracket L)
    (c.toLinearMap.comp (restriction (L := L) T))
    (c.surjective.comp (restriction_surjective (L := L) T))
    (coordinateBracket b T) (coordinateBracket_comp b S)

private theorem coordinateNilpotent (b : ComponentBases L) (S : LowerSet (Fin r → ℕ)) :
    LowerCentralVanishes (coordinateLieBracket b S) D.bound := by
  let T : Set (Fin r → ℕ) := ↑S
  let c := packedCoordinates b T
  exact @descended_nilpotent (Model L) (ComponentIndex b T → ℝ)
    (modelNorm L) (modelNormedSpace L) _ _ (taggedBracket L)
    (c.toLinearMap.comp (restriction (L := L) T))
    (c.surjective.comp (restriction_surjective (L := L) T))
    (coordinateBracket b T) (coordinateBracket_comp b S) D.bound (tagged_nilpotent L)


private def degreeSubspace (b : ComponentBases L) (S : Set (Fin r → ℕ)) (i : ℕ) :
    Submodule ℝ (ComponentIndex b S → ℝ) :=
  (ordinaryTail L i).comap ((supported L S).subtype.comp
    (packedCoordinates b S).symm.toLinearMap)

private theorem mem_degreeSubspace (b : ComponentBases L) (S : Set (Fin r → ℕ))
    (i : ℕ) (x : ComponentIndex b S → ℝ) :
    x ∈ degreeSubspace b S i ↔
      ((packedCoordinates b S).symm x).val ∈ ordinaryTail L i :=
  Iff.rfl

private theorem project_preserves_ordinary (S : Set (Fin r → ℕ)) (i : ℕ)
    {x : Model L} (hx : x ∈ ordinaryTail L i) :
    project L S x ∈ ordinaryTail L i := by
  apply mem_supported.mpr
  intro a ha
  rw [project_apply]
  split_ifs
  · exact mem_supported.mp hx a ha
  · rfl

private theorem degreeSubspace_dec (b : ComponentBases L) (S : Set (Fin r → ℕ)) :
    Antitone (degreeSubspace b S) := by
  intro i j hij x hx
  rw [mem_degreeSubspace] at hx ⊢
  apply mem_supported.mpr
  intro a ha
  exact mem_supported.mp hx a fun hb => ha (by
    change max 1 j ≤ totalDegree (index a) at hb
    change max 1 i ≤ totalDegree (index a)
    omega)

private theorem degreeSubspace_one (b : ComponentBases L) (S : Set (Fin r → ℕ)) :
    degreeSubspace b S 1 = ⊤ := by
  apply top_unique
  intro x _
  exact mem_supported.mpr fun a ha => (ha (tag_degree_pos a)).elim

private theorem degreeSubspace_triv (b : ComponentBases L) (S : Set (Fin r → ℕ))
    (i : ℕ) (hi : D.bound < i) : degreeSubspace b S i = ⊥ := by
  apply bot_unique
  intro x hx
  rw [mem_degreeSubspace] at hx
  have h : (packedCoordinates b S).symm x = 0 := by
    apply Subtype.ext
    funext a
    change ((packedCoordinates b S).symm x).val a = 0
    apply mem_supported.mp hx
    intro ha
    change max 1 i ≤ totalDegree (index a) at ha
    exact (not_le_of_gt (hi.trans_le' a.val.property)) ((le_max_right 1 i).trans ha)
  exact (Submodule.mem_bot ℝ).mpr ((packedCoordinates b S).symm.injective
    (h.trans (map_zero _).symm))

private theorem coordinateBracket_degree (b : ComponentBases L)
    (S : Set (Fin r → ℕ)) (i j : ℕ) {x y : ComponentIndex b S → ℝ}
    (hx : x ∈ degreeSubspace b S i) (hy : y ∈ degreeSubspace b S j) :
    coordinateBracket b S x y ∈ degreeSubspace b S (i+j) := by
  rw [mem_degreeSubspace, coordinateBracket, LinearEquiv.symm_apply_apply,
    restrictedRawBracket_coe]
  exact project_preserves_ordinary S (i+j) (ordinary_bracket i j
    ((mem_degreeSubspace b S i x).mp hx) ((mem_degreeSubspace b S j y).mp hy))

/-- BCH realization of each truncated tagged algebra and its ordinary filtration. -/
theorem realize_projection (b : ComponentBases L) (S : LowerSet (Fin r → ℕ)) :
    ∃ (P : NilpotentLieGroup.{0,0}) (F : FilteredLieGroup P D.bound)
      (a : supported L (S : Set (Fin r → ℕ)) ≃ₗ[ℝ] P.Algebra),
      P.lowerCentral (D.bound+1) = ⊥ ∧
      (∀ i x, a x ∈ F.lieLayer i ↔ x.val ∈ ordinaryTail L i) ∧
      ∀ (x y : supported L (S : Set (Fin r → ℕ))),
        (a.symm ⁅a x, a y⁆).val = project L (S : Set _) (bracket L x.val y.val) := by
  let T : Set (Fin r → ℕ) := ↑S
  let E := ComponentIndex b T → ℝ
  letI : InvBCHSpec.RealLieBracket E := coordinateLieBracket b S
  let c := packedCoordinates b T
  let B := (Pi.basisFun ℝ (ComponentIndex b T)).reindex (Fintype.equivFin _)
  let J (i : ℕ) : LieSubalgebra ℝ E :=
    { degreeSubspace b T i with
      lie_mem' := by
        intro x y hx hy
        exact degreeSubspace_dec b T (show i ≤ i+i by omega)
          (coordinateBracket_degree b T i i hx hy) }
  have Jtop : J 1 = ⊤ := by
    apply top_unique
    intro x _
    change x ∈ degreeSubspace b T 1
    simp [degreeSubspace_one]
  have Jzero : J 0 = ⊤ := by
    apply top_unique
    intro x _
    change x ∈ degreeSubspace b T 0
    apply degreeSubspace_dec b T (show 0 ≤ 1 by omega)
    simp [degreeSubspace_one]
  have Jtriv (i : ℕ) (hi : D.bound < i) : J i = ⊥ := by
    apply bot_unique
    intro x hx
    change x ∈ degreeSubspace b T i at hx
    rw [degreeSubspace_triv b T i hi] at hx
    exact hx
  have hs : LieModule.lowerCentralSeries ℝ E E D.bound = ⊥ :=
    coordinateNilpotent b S
  obtain ⟨P, _, a, F, hnil, _, hF, _, _⟩ := InvGrid.realizeRationalFiltration
    B D.bound D.bound hs J Jzero Jtop (degreeSubspace_dec b T) Jtriv
    (fun i j {_ _} hx hy => coordinateBracket_degree b T i j hx hy)
  refine ⟨P, F, c.trans a.toLinearEquiv, hnil, ?_, ?_⟩
  · intro i x
    exact (hF i (c x)).trans (by
      change (c x ∈ degreeSubspace b T i) ↔ _
      rw [mem_degreeSubspace, LinearEquiv.symm_apply_apply])
  · intro x y
    change (c.symm (a.symm ⁅a (c x), a (c y)⁆)).val = _
    rw [← a.map_lie, a.symm_apply_apply]
    change (c.symm (c (restrictedRawBracket (L := L) T
      (c.symm (c x)) (c.symm (c y))))).val = _
    rw [c.symm_apply_apply, c.symm_apply_apply, c.symm_apply_apply]
    exact restrictedRawBracket_coe T x y


/-- Evaluation of tags is a Lie map in any full-support realization. -/
def realizedEvaluation {G : NilpotentLieGroup.{0,0}}
    (a : supported L Set.univ ≃ₗ[ℝ] G.Algebra)
    (ha : ∀ (x y : supported L Set.univ),
      (a.symm ⁅a x, a y⁆).val = project L Set.univ (bracket L x.val y.val)) :
    G.Algebra →ₗ⁅ℝ⁆ N.Algebra where
  toLinearMap := (evaluate L).comp ((supported L Set.univ).subtype.comp a.symm.toLinearMap)
  map_lie' := by
    intro z w
    obtain ⟨x, rfl⟩ := a.surjective z
    obtain ⟨y, rfl⟩ := a.surjective w
    change evaluate L (a.symm ⁅a x, a y⁆).val =
      ⁅evaluate L (a.symm (a x)).val, evaluate L (a.symm (a y)).val⁆
    rw [ha, a.symm_apply_apply, a.symm_apply_apply]
    have h (v : Model L) : project L Set.univ v = v := by
      funext j
      simp [project_apply]
    rw [h, eval_bracket]

/-- Coordinate truncation is a Lie map between the realized groups' algebras. -/
def realizedProjection {G P : NilpotentLieGroup.{0,0}}
    (S : LowerSet (Fin r → ℕ))
    (a : supported L Set.univ ≃ₗ[ℝ] G.Algebra)
    (ha : ∀ (x y : supported L Set.univ),
      (a.symm ⁅a x, a y⁆).val = project L Set.univ (bracket L x.val y.val))
    (b : supported L (S : Set (Fin r → ℕ)) ≃ₗ[ℝ] P.Algebra)
    (hb : ∀ (x y : supported L (S : Set (Fin r → ℕ))),
      (b.symm ⁅b x, b y⁆).val = project L (S : Set _) (bracket L x.val y.val)) :
    G.Algebra →ₗ⁅ℝ⁆ P.Algebra where
  toLinearMap := b.toLinearMap.comp
    ((restriction (L := L) (S : Set (Fin r → ℕ))).comp
      ((supported L Set.univ).subtype.comp a.symm.toLinearMap))
  map_lie' := by
    intro z w
    obtain ⟨x, rfl⟩ := a.surjective z
    obtain ⟨y, rfl⟩ := a.surjective w
    let t : Set (Fin r → ℕ) := ↑S
    let p := restriction (L := L) t
    change b (p (a.symm ⁅a x, a y⁆).val) =
      ⁅b (p (a.symm (a x)).val), b (p (a.symm (a y)).val)⁆
    rw [a.symm_apply_apply, a.symm_apply_apply]
    apply b.symm.injective
    rw [b.symm_apply_apply]
    apply Subtype.ext
    change project L t (a.symm ⁅a x, a y⁆).val =
      (b.symm ⁅b (p x.val), b (p y.val)⁆).val
    have h (v : Model L) : project L Set.univ v = v := by
      funext j
      simp [project_apply]
    rw [ha, h, hb]
    exact (projection (N := N) L).1 S x.val y.val


private theorem packedBasis_component_zero (b : ComponentBases L)
    (S : Set (Fin r → ℕ)) (j : ComponentIndex b S) (a : Tag D)
    (h : a ≠ j.1.val) : (packedBasis b S j).val a = 0 := by
  by_cases ha : index a ∈ S
  · apply (b.basis a).repr.injective
    ext i
    rw [← packed_repr b S (packedBasis b S j) ⟨⟨a,ha⟩,i⟩, Module.Basis.repr_self_apply]
    have hn : j ≠ (⟨⟨a,ha⟩,i⟩ : ComponentIndex b S) :=
      fun hh => h (congrArg (fun j' : ComponentIndex b S => j'.1.val) hh).symm
    simp [hn]
  · exact mem_supported.mp (packedBasis b S j).property a ha

private theorem packedBasis_component_self (b : ComponentBases L)
    (S : Set (Fin r → ℕ)) (j : ComponentIndex b S) :
    (packedBasis b S j).val j.1.val = (b.basis j.1.val) j.2 := by
  rcases j with ⟨a, l⟩
  apply (b.basis a.val).repr.injective
  ext i
  rw [← packed_repr b S (packedBasis b S ⟨a,l⟩) ⟨a,i⟩,
    Module.Basis.repr_self_apply, Module.Basis.repr_self_apply]
  simp

private theorem packed_bilinear_entry (b : ComponentBases L)
    (S : Set (Fin r → ℕ)) (i j : ComponentIndex b S) (c : Tag D) :
    (bracket L (packedBasis b S i).val (packedBasis b S j).val c : N.Algebra) =
    if index i.1.val + index j.1.val = index c then
      ⁅(b.basis i.1.val i.2 : N.Algebra), (b.basis j.1.val j.2 : N.Algebra)⁆ else 0 := by
  rw [bracket_entry, Finset.sum_eq_single_of_mem i.1.val (Finset.mem_univ _)]
  · rw [Finset.sum_eq_single_of_mem j.1.val (Finset.mem_univ _)]
    · rw [packedBasis_component_self, packedBasis_component_self]
    · intro d _ hd
      rw [packedBasis_component_zero b S j d hd]
      simp
  · intro a _ ha
    simp [packedBasis_component_zero b S i a ha]

private theorem rational_zero {Q : ℝ} (hQ : 1 ≤ Q) : RationalEntryHeightAtMost 0 Q :=
  ⟨0, by simp, by simpa [rationalHeight] using hQ⟩

theorem packed_bracket_height {k d : ℕ} {M : FilteredNilmanifold N k}
    (B : AdaptedIntegralBasis M d) (b : ComponentBases L) {A : ℝ} {C : ℕ}
    (hA : 2 ≤ A) (h : IsControlledBasis b B A C) (S : Set (Fin r → ℕ))
    (i j l : ComponentIndex b S) :
    RationalEntryHeightAtMost
      ((packedBasis b S).repr
        (restrictedRawBracket (L := L) S (packedBasis b S i) (packedBasis b S j)) l)
      (Q A C) := by
  rw [packed_repr, restrictedRawBracket_coe, project_apply, ite_eq_left l.1.property]
  by_cases hab : index i.1.val + index j.1.val = index l.1.val
  · have he : bracket L (packedBasis b S i).val (packedBasis b S j).val l.1.val =
        ⟨⁅(b.basis i.1.val i.2 : N.Algebra), (b.basis j.1.val j.2 : N.Algebra)⁆,
          hab ▸ L.bracket_mem (b.basis i.1.val i.2).property (b.basis j.1.val j.2).property⟩ := by
      apply Subtype.ext
      rw [packed_bilinear_entry, ite_eq_left hab]
    rw [he]
    exact h.2.2 i.1.val j.1.val l.1.val i.2 j.2 l.2 hab
  · have he : bracket L (packedBasis b S i).val (packedBasis b S j).val l.1.val = 0 :=
      Subtype.ext (by rw [packed_bilinear_entry, ite_eq_right hab]; rfl)
    rw [he, map_zero, Finsupp.zero_apply]
    apply rational_zero
    unfold Q
    rw [← Real.exp_zero, Real.exp_le_exp]
    unfold power
    positivity

theorem packed_eval_height {k d : ℕ} {M : FilteredNilmanifold N k}
    (B : AdaptedIntegralBasis M d) (b : ComponentBases L) {A : ℝ} {C : ℕ}
    (h : IsControlledBasis b B A C) (S : Set (Fin r → ℕ)) (i : ComponentIndex b S) (l : Fin d) :
    RationalEntryHeightAtMost (B.basis.repr (evaluate L (packedBasis b S i).val) l) (Q A C) := by
  rw [evaluate_apply, Finset.sum_eq_single_of_mem i.1.val (Finset.mem_univ _)]
  · rw [packedBasis_component_self]
    exact h.2.1 i.1.val i.2 l
  · intro a _ ha
    rw [packedBasis_component_zero b S i a ha]
    rfl


private theorem packed_supported_span (b : ComponentBases L)
    (S T : Set (Fin r → ℕ)) :
    (supported L T).comap (supported L S).subtype =
      Submodule.span ℝ (packedBasis b S '' {j | index j.1.val ∈ T}) := by
  ext x
  rw [(packedBasis b S).mem_span_image]
  change x.val ∈ supported L T ↔ _
  constructor
  · intro hx j hj
    change index j.1.val ∈ T
    by_contra hn
    have hzero := mem_supported.mp hx j.1.val hn
    exact (Finsupp.mem_support_iff.mp hj) (by rw [packed_repr, hzero, map_zero]; rfl)
  · intro hx
    apply mem_supported.mpr
    intro a ha
    by_cases hs : index a ∈ S
    · apply (b.basis a).repr.injective
      ext i
      let j : ComponentIndex b S := ⟨⟨a,hs⟩,i⟩
      rw [map_zero, Finsupp.zero_apply]
      change (b.basis a).repr (x.val a) i = 0
      rw [← packed_repr b S x j]
      by_contra hn
      exact ha (hx (Finsupp.mem_support_iff.mpr hn))
    · exact mem_supported.mp x.property a hs

private def taggedLayer (L : Filtration N D) (α : Fin r → ℕ) : Submodule ℝ (Model L) :=
  if α ∈ D.indices then tail L α else ⊥

private theorem tag_tail_outside (α : Fin r → ℕ) (ha : α ∉ D.indices) :
    tail L α = ⊥ := by
  apply bot_unique
  intro x hx
  exact (Submodule.mem_bot ℝ).mpr (funext fun a =>
    mem_supported.mp hx a fun h => ha (D.downwardClosed h a.property.1))

private theorem taggedLayer_eq (L : Filtration N D) (α : Fin r → ℕ) :
    taggedLayer L α = tail L α := by
  by_cases h : α ∈ D.indices
  · simp [taggedLayer, h]
  · rw [taggedLayer, ite_eq_right h, tag_tail_outside α h]

private theorem project_preserves_tail (S : Set (Fin r → ℕ)) (α : Fin r → ℕ)
    {x : Model L} (hx : x ∈ tail L α) : project L S x ∈ tail L α := by
  exact mem_supported.mpr fun a ha => by simp [project_apply, mem_supported.mp hx a ha]

set_option maxHeartbeats 600000 in
theorem realizedMultifiltration {P : NilpotentLieGroup.{0,0}}
    (S : Set (Fin r → ℕ)) (a : supported L S ≃ₗ[ℝ] P.Algebra)
    (ha : ∀ (x y : supported L S),
      (a.symm ⁅a x, a y⁆).val = project L S (bracket L x.val y.val)) :
    ∃ F : Filtration P D, ∀ α (x : supported L S),
      a x ∈ F.layer α ↔ if α ∈ D.indices then x.val ∈ tail L α else x = 0 := by
  let mapTail (α : Fin r → ℕ) :=
    ((taggedLayer L α).comap (supported L S).subtype).map a.toLinearMap
  have hmem (α) (x : supported L S) :
      a x ∈ mapTail α ↔ x.val ∈ taggedLayer L α := by
    change a x ∈ ((taggedLayer L α).comap (supported L S).subtype).map a.toLinearMap ↔ _
    rw [Submodule.mem_map_equiv, a.symm_apply_apply]
    rfl
  refine ⟨⟨mapTail, ?_, ?_, ?_, ?_⟩, ?_⟩
  · apply top_unique
    intro z _
    obtain ⟨x, rfl⟩ := a.surjective z
    rw [hmem, taggedLayer_eq]
    exact mem_supported.mpr fun t ht => (ht (fun _ => Nat.zero_le _)).elim
  · intro α β h z hz
    obtain ⟨x, rfl⟩ := a.surjective z
    rw [hmem, taggedLayer_eq] at hz ⊢
    exact mem_supported.mpr fun j hj => mem_supported.mp hz j fun hβ => hj (h.trans hβ)
  · intro α hα
    apply bot_unique
    intro z hz
    obtain ⟨x, rfl⟩ := a.surjective z
    rw [hmem, taggedLayer, ite_eq_right hα, Submodule.mem_bot] at hz
    have hzero : x = 0 := Subtype.ext hz
    simp [hzero]
  · intro α β z w hz hw
    obtain ⟨x, rfl⟩ := a.surjective z
    obtain ⟨y, rfl⟩ := a.surjective w
    rw [hmem, taggedLayer_eq] at hz hw
    rw [← a.apply_symm_apply ⁅a x, a y⁆, hmem, taggedLayer_eq, ha]
    exact project_preserves_tail S (α+β) (tail_bracket α β hz hw)
  · intro α x
    rw [hmem, taggedLayer]
    by_cases h : α ∈ D.indices
    · simp [h]
    · simp only [h, ite_false, Submodule.mem_bot]
      exact ⟨fun he => Subtype.ext he, fun he => congrArg Subtype.val he⟩


private def liftCoefficient (p : Trajectory L) (a : MultiIndex r D.bound) : Model L :=
  fun c => if h : a = c.val then ⟨p.coefficient a, h ▸ p.mem_layer a⟩ else 0

private theorem liftCoefficient_mem (p : Trajectory L) (a : MultiIndex r D.bound) :
    liftCoefficient p a ∈ tail L a.val := by
  apply mem_supported.mpr
  intro c hc
  have he : a ≠ c.val := fun h => hc (by simp [h])
  simp [liftCoefficient, he]

private theorem lift_sum_coefficients (p : Trajectory L) (x : Fin r → ℝ) :
    lift p x = ∑ a : MultiIndex r D.bound, monomial a.val x • liftCoefficient p a := by
  funext c
  simp only [Finset.sum_apply, Pi.smul_apply]
  rw [Finset.sum_eq_single_of_mem c.val (Finset.mem_univ _)]
  · simp [liftCoefficient, lift]
  · intro a _ ha
    simp [liftCoefficient, ha]

/-- Each projected logarithmic trajectory has adapted coefficients in the realized layers. -/
theorem realized_lift_adapted {b : ComponentBases L} {q : ℕ} {S : Set (Fin r → ℕ)}
    (G : GridModel b q S) (p : Trajectory L) :
    ∃ P : Trajectory G.filtration, ∀ x,
      P.logPolynomial x = G.coordinates (restriction (L := L) S (lift p x)) := by
  let c (a : MultiIndex r D.bound) :=
    G.coordinates (restriction (L := L) S (liftCoefficient p a))
  have hc (a : MultiIndex r D.bound) : c a ∈ G.filtration.layer a.val := by
    change G.coordinates (restriction (L := L) S (liftCoefficient p a)) ∈ _
    rw [G.layer_coordinates]
    by_cases ha : a.val ∈ D.indices
    · rw [ite_eq_left ha]
      exact project_preserves_tail S a.val (liftCoefficient_mem p a)
    · rw [ite_eq_right ha]
      apply Subtype.ext
      funext j
      have hh : a ≠ j.val := fun h => ha (h ▸ j.property.1)
      simp [restriction_coe, project_apply, liftCoefficient, hh]
  refine ⟨⟨c,hc⟩, fun x => ?_⟩
  rw [lift_sum_coefficients]
  simp only [Trajectory.logPolynomial, map_sum, map_smul, c]

private structure TaggedRealization (L : Filtration N D) (S : Set (Fin r → ℕ)) where
  group : NilpotentLieGroup.{0,0}
  ordinary : FilteredLieGroup group D.bound
  coordinates : supported L S ≃ₗ[ℝ] group.Algebra
  nilpotent : group.lowerCentral (D.bound + 1) = ⊥
  ordinary_mem : ∀ i x, coordinates x ∈ ordinary.lieLayer i ↔ x.val ∈ ordinaryTail L i
  bracket_mem : ∀ (x y : supported L S),
    (coordinates.symm ⁅coordinates x, coordinates y⁆).val =
      project L S (bracket L x.val y.val)

private def taggedRealization (b : ComponentBases L) (S : LowerSet (Fin r → ℕ)) :
    TaggedRealization L (S : Set (Fin r → ℕ)) := Classical.choice <| by
  obtain ⟨G, F, a, hn, hF, ha⟩ := realize_projection b S
  exact ⟨⟨G,F,a,hn,hF,ha⟩⟩

private abbrev packedDim (b : ComponentBases L) (S : Set (Fin r → ℕ)) :=
  Fintype.card (ComponentIndex b S)

private def referenceBasis {S : Set (Fin r → ℕ)}
    (R : TaggedRealization L S) (b : ComponentBases L) :
    Module.Basis (Fin (packedDim b S)) ℝ R.group.Algebra :=
  ((packedBasis b S).map R.coordinates).reindex (Fintype.equivFin _)

private theorem reference_repr {S : Set (Fin r → ℕ)}
    (R : TaggedRealization L S) (b : ComponentBases L)
    (x : supported L S) (j : ComponentIndex b S) :
    (referenceBasis R b).repr (R.coordinates x) (Fintype.equivFin _ j) =
      (packedBasis b S).repr x j := by
  simp [referenceBasis]

private theorem reference_apply {S : Set (Fin r → ℕ)}
    (R : TaggedRealization L S) (b : ComponentBases L) (j : ComponentIndex b S) :
    referenceBasis R b (Fintype.equivFin _ j) = R.coordinates (packedBasis b S j) := by
  simp [referenceBasis]

private theorem reference_height {S : Set (Fin r → ℕ)}
    (R : TaggedRealization L S) (b : ComponentBases L)
    {k d : ℕ} {M : FilteredNilmanifold N k} (B : AdaptedIntegralBasis M d)
    {A : ℝ} {C : ℕ} (hA : 2 ≤ A) (h : IsControlledBasis b B A C) :
    ∀ i j l, RationalEntryHeightAtMost
      ((referenceBasis R b).repr ⁅referenceBasis R b i, referenceBasis R b j⁆ l) (Q A C) := by
  intro i j l
  obtain ⟨i, rfl⟩ := (Fintype.equivFin (ComponentIndex b S)).surjective i
  obtain ⟨j, rfl⟩ := (Fintype.equivFin (ComponentIndex b S)).surjective j
  obtain ⟨l, rfl⟩ := (Fintype.equivFin (ComponentIndex b S)).surjective l
  rw [reference_apply, reference_apply]
  have he : ⁅R.coordinates (packedBasis b S i), R.coordinates (packedBasis b S j)⁆ =
      R.coordinates (restrictedRawBracket (L := L) S (packedBasis b S i) (packedBasis b S j)) := by
    apply R.coordinates.symm.injective
    rw [R.coordinates.symm_apply_apply]
    apply Subtype.ext
    rw [R.bracket_mem, restrictedRawBracket_coe]
  rw [he, reference_repr]
  exact packed_bracket_height B b hA h S i j l

private theorem reference_support_span {S : Set (Fin r → ℕ)}
    (R : TaggedRealization L S) (b : ComponentBases L) (T : Set (Fin r → ℕ)) :
    ((supported L T).comap (supported L S).subtype).map R.coordinates.toLinearMap =
      Submodule.span ℝ (referenceBasis R b ''
        {j | index ((Fintype.equivFin (ComponentIndex b S)).symm j).1.val ∈ T}) := by
  rw [packed_supported_span b S T, Submodule.map_span, Set.image_image]
  congr 1
  ext y
  constructor
  · rintro ⟨j, hj, rfl⟩
    refine ⟨Fintype.equivFin _ j, ?_, reference_apply R b j⟩
    simpa using hj
  · rintro ⟨j, hj, rfl⟩
    let i := (Fintype.equivFin (ComponentIndex b S)).symm j
    refine ⟨i, hj, ?_⟩
    simpa [i] using (reference_apply R b i).symm

private theorem reference_grid {S : Set (Fin r → ℕ)} (R : TaggedRealization L S)
    (b : ComponentBases L) (q : ℕ) (x : supported L S) :
    (referenceBasis R b).equivFun (R.coordinates x) ∈ GridsSpec.Grid (packedDim b S) q ↔
      x.val ∈ grid b q := by
  rw [packed_grid_iff]
  constructor
  · rintro ⟨z, hz⟩ j
    refine ⟨z (Fintype.equivFin _ j), ?_⟩
    rw [← reference_repr R b x j, ← Module.Basis.equivFun_apply]
    exact (congrFun hz _).symm
  · intro hx
    choose z hz using hx
    refine ⟨fun j => z ((Fintype.equivFin _).symm j), ?_⟩
    funext j
    obtain ⟨j, rfl⟩ := (Fintype.equivFin (ComponentIndex b S)).surjective j
    change (q : ℝ) * (z ((Fintype.equivFin _).symm (Fintype.equivFin _ j)) : ℝ) = _
    rw [Equiv.symm_apply_apply, ← hz j, ← reference_repr R b x j]
    rfl

private theorem reference_group_grid {S : Set (Fin r → ℕ)} (R : TaggedRealization L S)
    (b : ComponentBases L) (q : ℕ) (x : supported L S) :
    R.group.exp (R.coordinates x) ∈
        GridsSpec.expCoords (referenceBasis R b) '' GridsSpec.Grid (packedDim b S) q ↔
      x.val ∈ grid b q := by
  rw [← reference_grid R b q x]
  constructor
  · rintro ⟨y, hy, he⟩
    apply (show (referenceBasis R b).equivFun (R.coordinates x) = y from ?_).symm ▸ hy
    apply (referenceBasis R b).equivFun.symm.injective
    rw [LinearEquiv.symm_apply_apply]
    exact ((Bch.diffeomorphism R.group).1.injective he).symm
  · intro hx
    exact ⟨_, hx, congrArg R.group.exp ((referenceBasis R b).equivFun.symm_apply_apply _)⟩


private theorem card_control {A : ℝ} {C d e : ℕ} (h : ControlledCount A C d) (he : e ≤ d) :
    ControlledCount A C e := (Nat.cast_le.mpr he).trans h

private theorem height_weaken {x U V : ℝ}
    (h : RationalEntryHeightAtMost x U) (hUV : U ≤ V) : RationalEntryHeightAtMost x V := by
  obtain ⟨q, hq, hh⟩ := h
  exact ⟨q,hq,hh.trans hUV⟩

private theorem count_weaken {A : ℝ} {C E d : ℕ} (hA : 2 ≤ A) (hCE : C ≤ E)
    (h : ControlledCount A C d) : ControlledCount A E d := by
  exact h.trans (pow_le_pow_right₀ (by linarith) hCE)

private theorem controlled_reference_span {E : Type*} [AddCommGroup E] [Module ℝ E]
    {d : ℕ} (b b' : Module.Basis (Fin d) ℝ E) (I : Set (Fin d)) {A : ℝ} {C : ℕ}
    (hd : ControlledCount A C d)
    (hM : ∀ i j, RationalEntryHeightAtMost (b'.repr (b i) j) (Q A C)) :
    ControlledSubspace A C
      ((Submodule.span ℝ (b '' I)).map b'.equivFun.toLinearMap) := by
  letI : Fintype I := Fintype.ofFinite I
  let m := Fintype.card I
  let e := (Fintype.equivFin I).symm
  let idx (t : Fin m) : Fin d := (e t).val
  have hi : Function.Injective idx := Subtype.val_injective.comp e.injective
  choose R hR hRh using hM
  let M : Matrix (Fin d) (Fin m) ℚ := fun l j => R (idx j) l
  have he : (fun j l => (M l j : ℝ)) = fun j => b'.equivFun (b (idx j)) :=
    funext fun j => funext fun l => hR (idx j) l
  refine ⟨m, M, hd, card_control hd (by simpa using Fintype.card_le_of_injective idx hi),
    fun l j => hRh (idx j) l, ?_, ?_⟩
  · rw [he]
    exact (b.linearIndependent.comp idx hi).map' _
      (LinearMap.ker_eq_bot.mpr b'.equivFun.injective)
  · rw [he, Submodule.map_span, Set.image_image]
    congr 1
    ext x
    constructor
    · rintro ⟨j, rfl⟩
      exact ⟨idx j, (e j).property, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨e.symm ⟨i,hi⟩, by simp [idx]⟩

private theorem rational_reference_filtration {S : Set (Fin r → ℕ)}
    (R : TaggedRealization L S) (b : ComponentBases L) {Q : ℝ} (hQ : 1 ≤ Q) :
    InvGridSpec.RationalFiltration (referenceBasis R b) R.ordinary Q := by
  intro i _
  let I : Set (Fin (packedDim b S)) :=
    {j | max 1 i ≤ totalDegree (index ((Fintype.equivFin (ComponentIndex b S)).symm j).1.val)}
  letI : Fintype I := Fintype.ofFinite I
  let m := Fintype.card I
  let e := (Fintype.equivFin I).symm
  let idx (t : Fin m) : Fin (packedDim b S) := (e t).val
  refine ⟨m, fun t => referenceBasis R b (idx t),
    (referenceBasis R b).linearIndependent.comp idx (Subtype.val_injective.comp e.injective),
    ?_, ?_⟩
  · have hh : Set.range (fun t => referenceBasis R b (idx t)) = referenceBasis R b '' I := by
      ext x
      constructor
      · rintro ⟨t, rfl⟩
        exact ⟨idx t, (e t).property, rfl⟩
      · rintro ⟨j, hj, rfl⟩
        exact ⟨e.symm ⟨j,hj⟩, by simp [idx]⟩
    rw [hh]
    change (Submodule.span ℝ (referenceBasis R b '' I) : Set R.group.Algebra) = R.ordinary.lieLayer i
    have hspan := reference_support_span R b {a | max 1 i ≤ totalDegree a}
    change _ = Submodule.span ℝ (referenceBasis R b '' I) at hspan
    rw [← hspan]
    ext z
    obtain ⟨x, rfl⟩ := R.coordinates.surjective z
    change R.coordinates x ∈ ((ordinaryTail L i).comap (supported L S).subtype).map
      R.coordinates.toLinearMap ↔ _
    rw [Submodule.mem_map_equiv, R.coordinates.symm_apply_apply]
    exact (R.ordinary_mem i x).symm
  · intro j l
    rw [Module.Basis.repr_self_apply]
    split_ifs
    · exact ⟨1, by simp, by simpa [rationalHeight] using hQ⟩
    · exact rational_zero hQ


private theorem cutoffMonotone {P : NilpotentLieGroup.{u,v}} {s t : ℕ}
    (h : P.lowerCentral (s+1) = ⊥) (hst : s ≤ t) :
    P.lowerCentral (t+1) = ⊥ := by
  unfold NilpotentLieGroup.lowerCentral at h ⊢
  simp only [Nat.add_sub_cancel] at h ⊢
  exact bot_unique (h ▸ LieModule.antitone_lowerCentralSeries ℝ P.Algebra P.Algebra hst)

open InvGridSpec GridsSpec

private theorem has_grid_model {S : Set (Fin r → ℕ)} (R : TaggedRealization L S)
    (b : ComponentBases L) (q s C E : ℕ) (A : ℝ)
    (hadapt : ∀ (P : NilpotentLieGroup.{0,0}) (d : ℕ)
        (b₀ : Module.Basis (Fin d) ℝ P.Algebra) (F : FilteredLieGroup P D.bound)
        (q : ℕ) (Γ : Subgroup P.G),
      P.lowerCentral (s+1) = ⊥ → ControlledCount A C d → 0 < q → (q : ℝ) ≤ Q A C →
      (∀ i j l, RationalEntryHeightAtMost (b₀.repr ⁅b₀ i,b₀ j⁆ l) (Q A C)) →
      RationalFiltration b₀ F (Q A C) →
      (Γ : Set P.G) = expCoords b₀ '' Grid d q →
      ∃ (Y : FilteredNilmanifold P D.bound) (B : AdaptedIntegralBasis Y d),
        Y.lattice = Γ ∧ (∀ i, Y.layer i = F.layer i) ∧
        B.structureConstantsHeightAtMost (Q A E) ∧
        (∀ i j, RationalEntryHeightAtMost (b₀.repr (B.basis i) j) (Q A E)) ∧
        (∀ i j, RationalEntryHeightAtMost (B.basis.repr (b₀ i) j) (Q A E)))
    (hs : D.bound ≤ s) (hd : ControlledCount A C (packedDim b S))
    (hq : 0 < q) (hqC : (q : ℝ) ≤ Q A C)
    (hA : 2 ≤ A) (hQ : 1 ≤ Q A C)
    (hb : ∀ i j l, RationalEntryHeightAtMost
      ((referenceBasis R b).repr ⁅referenceBasis R b i, referenceBasis R b j⁆ l) (Q A C))
    (Γ : Subgroup R.group.G)
    (hΓ : (Γ : Set R.group.G) =
      expCoords (referenceBasis R b) '' Grid (packedDim b S) q) :
    ∃ (Y : FilteredNilmanifold R.group D.bound)
      (B : AdaptedIntegralBasis Y (packedDim b S)) (F : Filtration R.group D),
      ControlledFiltration B A (max C E) F ∧
      (∀ x : supported L S, R.group.exp (R.coordinates x) ∈ Y.lattice ↔ x.val ∈ grid b q) ∧
      (∀ i (x : supported L S), R.coordinates x ∈ Y.lieLayer i ↔ x.val ∈ ordinaryTail L i) ∧
      ∀ α (x : supported L S), R.coordinates x ∈ F.layer α ↔
        if α ∈ D.indices then x.val ∈ tail L α else x = 0 := by
  obtain ⟨Y, B, hY, hYord, hB, hBW, hWB⟩ := hadapt R.group (packedDim b S)
    (referenceBasis R b) R.ordinary q Γ (cutoffMonotone R.nilpotent hs)
    hd hq hqC hb (rational_reference_filtration R b hQ) hΓ
  obtain ⟨F, hF⟩ := realizedMultifiltration S R.coordinates R.bracket_mem
  refine ⟨Y,B,F,⟨count_weaken hA (le_max_left _ _) hd, ?_, ?_⟩, ?_, ?_, hF⟩
  · intro i j k
    exact height_weaken (hB i j k) (q_le_q hA (le_max_right _ _))
  · intro α hα
    let I : Set (Fin (packedDim b S)) :=
      {j | α ≤ index ((Fintype.equivFin (ComponentIndex b S)).symm j).1.val}
    have he : F.layer α = Submodule.span ℝ (referenceBasis R b '' I) := by
      have hspan := reference_support_span R b (Set.Ici α)
      change ((tail L α).comap (supported L S).subtype).map R.coordinates.toLinearMap = _ at hspan
      change _ = Submodule.span ℝ (referenceBasis R b '' I) at hspan
      rw [← hspan]
      ext z
      obtain ⟨x, rfl⟩ := R.coordinates.surjective z
      rw [hF α x, ite_eq_left hα, Submodule.mem_map_equiv, R.coordinates.symm_apply_apply]
      rfl
    rw [he]
    exact controlled_reference_span (referenceBasis R b) B.basis I
      (count_weaken hA (le_max_left _ _) hd) (fun i j =>
        height_weaken (hWB i j) (q_le_q hA (le_max_right _ _)))
  · intro x
    rw [hY]
    change R.group.exp (R.coordinates x) ∈ (Γ : Set R.group.G) ↔ _
    rw [hΓ, reference_group_grid]
  · intro i x
    change R.group.exp (R.coordinates x) ∈ Y.layer i ↔ _
    rw [hYord i]
    exact R.ordinary_mem i x

private theorem controlledFiltration_weaken {P : NilpotentLieGroup.{0,0}}
    {r k d : ℕ} {Y : FilteredNilmanifold P k} {D : DegreeSet r}
    (B : AdaptedIntegralBasis Y d) (F : Filtration P D)
    {A : ℝ} {C E : ℕ} (hA : 2 ≤ A) (hCE : C ≤ E)
    (h : ControlledFiltration B A C F) : ControlledFiltration B A E F := by
  refine ⟨count_weaken hA hCE h.1,
    fun i j l => height_weaken (h.2.1 i j l) (q_le_q hA hCE), ?_⟩
  intro α hα
  obtain ⟨m, A₀, hd, hm, hA₀, hlin, hspan⟩ := h.2.2 α hα
  exact ⟨m, A₀, count_weaken hA hCE hd, count_weaken hA hCE hm,
    fun i j => (hA₀ i j).trans (q_le_q hA hCE), hlin, hspan⟩

private def expEquiv (G : NilpotentLieGroup.{u,v}) : G.Algebra ≃ G.G :=
  ⟨G.exp, G.log, (Bch.diffeomorphism G).1, (Bch.diffeomorphism G).2.1⟩

private theorem one_le_Q {A : ℝ} (hA : 2 ≤ A) (C : ℕ) : 1 ≤ Q A C := by
  unfold Q power
  rw [← Real.exp_zero, Real.exp_le_exp]
  exact pow_nonneg (by linarith) _

set_option maxHeartbeats 2500000 in
theorem lattice : GradedSpec.latticeStatement.{u,v} := by
  intro r K s k C m
  obtain ⟨C₁, hbasis⟩ := basis.{u,v} r K C
  let t := max s K
  let E := max C C₁
  obtain ⟨C₂, hdiv⟩ := InvGrid.divisibility.{0,0,u,v} t k E
  let E' := max E C₂
  choose adapt hadapt using fun i : Fin (K+1) => InvGrid.adaptedGrid.{0,0} t i.val E'
  let H := max E' (Finset.univ.sup adapt)
  refine ⟨H, ?_⟩
  intro N D d M B L S A hA hD hN hL cover
  obtain ⟨b, hb⟩ := hbasis B L A hA hD hL
  let R := taggedRealization b (⊤ : LowerSet (Fin r → ℕ))
  let P (j : Fin m) := taggedRealization b (S j)
  let a := realizedEvaluation R.coordinates R.bracket_mem
  let p (j : Fin m) := realizedProjection (S j) R.coordinates R.bracket_mem
    (P j).coordinates (P j).bracket_mem
  have hRt := cutoffMonotone R.nilpotent (hD.trans (le_max_right s K))
  have hPt (j) := cutoffMonotone (P j).nilpotent (hD.trans (le_max_right s K))
  have hNt := cutoffMonotone hN (le_max_left s K)
  let e := exponentialMap t t hRt hNt a
  let f (j : Fin m) := exponentialMap t t hRt (hPt j) (p j)
  have he (x : supported L Set.univ) :
      e (R.group.exp (R.coordinates x)) = N.exp (evaluate L x.val) := by
    rw [show e _ = _ from exponentialMap_exp t t hRt hNt a (R.coordinates x)]
    change N.exp (evaluate L (R.coordinates.symm (R.coordinates x)).val) = _
    rw [R.coordinates.symm_apply_apply]
  have hf (j) (x : supported L Set.univ) :
      f j (R.group.exp (R.coordinates x)) =
        (P j).group.exp ((P j).coordinates (restriction (L := L) (S j : Set _) x.val)) := by
    rw [show f j _ = _ from exponentialMap_exp t t hRt (hPt j) (p j) (R.coordinates x)]
    change (P j).group.exp ((P j).coordinates
      (restriction (L := L) (S j : Set _) (R.coordinates.symm (R.coordinates x)).val)) = _
    rw [R.coordinates.symm_apply_apply]
  let target : Fin 1 → LatticeTarget.{0,0,u,v} (N := R.group) k :=
    fun _ => ⟨N, d, M, B, a⟩
  have hTarget : ∀ j, TargetBound (referenceBasis R b) t A E (target j) := by
    intro j
    refine ⟨hNt, count_weaken hA (le_max_left _ _) hL.1,
      fun i j l => height_weaken (hL.2.1 i j l) (q_le_q hA (le_max_left _ _)), ?_⟩
    intro i l
    obtain ⟨i, rfl⟩ := (Fintype.equivFin (ComponentIndex b Set.univ)).surjective i
    change RationalEntryHeightAtMost (B.basis.repr (a
      (referenceBasis R b (Fintype.equivFin _ i))) l) (Q A E)
    rw [reference_apply]
    change RationalEntryHeightAtMost (B.basis.repr (evaluate L
      (R.coordinates.symm (R.coordinates (packedBasis b Set.univ i))).val) l) (Q A E)
    rw [R.coordinates.symm_apply_apply]
    exact height_weaken (packed_eval_height B b hb Set.univ i l)
      (q_le_q hA (le_max_right _ _))
  have hcount (T : Set (Fin r → ℕ)) : ControlledCount A E (packedDim b T) :=
    count_weaken hA (le_max_right _ _) (card_control hb.1 (packed_card b T))
  have hsingle : ControlledCount A E 1 := by
    simp only [ControlledCount, power, Nat.cast_one]
    exact one_le_pow₀ (by linarith)
  obtain ⟨q, hq, hqC₂, hΓ⟩ := hdiv A hA R.group _ 1 (referenceBasis R b) target hRt
    (hcount Set.univ) hsingle (fun i j l =>
      height_weaken (reference_height R b B hA hb i j l) (q_le_q hA (le_max_right _ _))) hTarget
  obtain ⟨Γ, hΓ, hmaps⟩ := hΓ q hq (dvd_refl _)
  have hΓmem (x : supported L Set.univ) :
      R.group.exp (R.coordinates x) ∈ Γ ↔ x.val ∈ grid b q := by
    change R.group.exp (R.coordinates x) ∈ (Γ : Set R.group.G) ↔ _
    rw [hΓ, reference_group_grid]
  let Λ (j : Fin m) := Γ.map (f j)
  have hΛmem (j) (y : supported L (S j : Set (Fin r → ℕ))) :
      (P j).group.exp ((P j).coordinates y) ∈ Λ j ↔ y.val ∈ grid b q := by
    constructor
    · rintro ⟨g, hg, hgy⟩
      obtain ⟨x, rfl⟩ := ((R.coordinates.toEquiv.trans (expEquiv R.group))).surjective g
      change f j (R.group.exp (R.coordinates x)) = _ at hgy
      rw [hf j x] at hgy
      have heq := (P j).coordinates.injective ((expEquiv (P j).group).injective hgy)
      rw [← heq]
      exact (grid_intersection b q S cover x.val).mp ((hΓmem x).mp hg) j
    · intro hy
      let x : supported L Set.univ :=
        ⟨y.val, mem_supported.mpr (fun j hj => (hj (Set.mem_univ _)).elim)⟩
      refine ⟨R.group.exp (R.coordinates x), (hΓmem x).mpr hy, ?_⟩
      rw [hf j x]
      congr 2
      exact Subtype.ext (project_of_supported y.property)
  have hΛ (j) : (Λ j : Set (P j).group.G) =
      expCoords (referenceBasis (P j) b) '' Grid (packedDim b (S j : Set _)) q := by
    ext g
    obtain ⟨y, rfl⟩ := ((P j).coordinates.toEquiv.trans (expEquiv (P j).group)).surjective g
    exact (hΛmem j y).trans (reference_group_grid (P j) b q y).symm
  let i : Fin (K+1) := ⟨D.bound, Nat.lt_succ_of_le hD⟩
  have hq' : (q : ℝ) ≤ Q A E' := hqC₂.trans (q_le_q hA (le_max_right _ _))
  have hE' : E ≤ E' := le_max_left _ _
  have hAdapt (T : Set (Fin r → ℕ)) (Z : TaggedRealization L T)
      (Γ₀ : Subgroup Z.group.G)
      (hΓ₀ : (Γ₀ : Set Z.group.G) =
        expCoords (referenceBasis Z b) '' Grid (packedDim b T) q) :=
    has_grid_model Z b q t E' (adapt i) A (hadapt i A hA)
      (hD.trans (le_max_right s K)) (count_weaken hA hE' (hcount T)) hq hq' hA (one_le_Q hA E')
      (fun i j l => height_weaken (reference_height Z b B hA hb i j l)
        (q_le_q hA ((le_max_right C C₁).trans hE'))) Γ₀ hΓ₀
  obtain ⟨X, BX, FX, hFX, hXg, hXord, hXmulti⟩ := hAdapt Set.univ R Γ hΓ
  choose Y BY FY hFY hYg hYord hYmulti using fun j => hAdapt (S j : Set _) (P j) (Λ j) (hΛ j)
  let G : GridModel b q Set.univ :=
    ⟨R.group, X, _, BX, FX, R.coordinates, R.bracket_mem, hXg, hXord, hXmulti⟩
  let G' (j : Fin m) : GridModel b q (S j : Set _) :=
    ⟨(P j).group, Y j, _, BY j, FY j, (P j).coordinates, (P j).bracket_mem,
      hYg j, hYord j, hYmulti j⟩
  have hH : max E' (adapt i) ≤ H := max_le_max_left _ (Finset.le_sup (Finset.mem_univ i))
  have hbH : IsControlledBasis b B A H := ⟨count_weaken hA (by dsimp [H,E',E]; omega) hb.1,
    fun a i j => height_weaken (hb.2.1 a i j) (q_le_q hA (by dsimp [H,E',E]; omega)),
    fun a b' c i j l h => height_weaken (hb.2.2 a b' c i j l h)
      (q_le_q hA (by dsimp [H,E',E]; omega))⟩
  have hFcoord (j : Fin m) (x : supported L Set.univ) :
      ∃ y : supported L (S j : Set (Fin r → ℕ)),
        y.val = project L (S j : Set _) x.val ∧
        f j (R.group.exp (R.coordinates x)) =
          (P j).group.exp ((P j).coordinates y) :=
    ⟨restriction (L := L) (S j : Set _) x.val, rfl, hf j x⟩
  have hYX := lattice_intersection_of_coordinates S cover
    (R.coordinates.toEquiv.trans (expEquiv R.group))
    (fun j => (P j).coordinates.toEquiv.trans (expEquiv (P j).group))
    (fun j => f j) (X.lattice : Set R.group.G)
    (fun j => ((Y j).lattice : Set (P j).group.G)) hXg hYg hFcoord
  refine ⟨b, q, G, G', e, f, hq, hq'.trans (q_le_q hA (le_max_left _ _)), hbH,
    controlledFiltration_weaken BX FX hA hH hFX,
    fun j => controlledFiltration_weaken (BY j) (FY j) hA hH (hFY j),
    exponentialMap_continuous t t hRt hNt a,
    fun j => exponentialMap_continuous t t hRt (hPt j) (p j), he, hFcoord, ?_, hYX.1, hYX.2⟩
  intro g hg
  obtain ⟨x, rfl⟩ := (R.coordinates.toEquiv.trans (expEquiv R.group)).surjective g
  have hx := (hXg x).mp hg
  let z := (referenceBasis R b).equivFun (R.coordinates x)
  have hz : z ∈ Grid (packedDim b Set.univ) q := (reference_grid R b q x).mpr hx
  have hez := hmaps 0 z hz
  change N.exp (a ((referenceBasis R b).equivFun.symm z)) ∈ M.lattice at hez
  rw [show (referenceBasis R b).equivFun.symm z = R.coordinates x from
    (referenceBasis R b).equivFun.symm_apply_apply _] at hez
  change e (R.group.exp (R.coordinates x)) ∈ M.lattice
  rw [show e _ = _ from exponentialMap_exp t t hRt hNt a (R.coordinates x)]
  exact hez


/-- Evaluation sends the tail at an index into the corresponding original layer. -/
theorem evaluate_mem_layer (α : Fin r → ℕ) (x : Model L) (hx : x ∈ tail L α) :
    evaluate L x ∈ L.layer α := by
  rw [evaluate_apply]
  apply Submodule.sum_mem
  intro j _
  by_cases h : α ≤ index j
  · exact L.decreasing h (x j).property
  · rw [mem_supported.mp hx j h]
    exact Submodule.zero_mem _

/-- The induced map on right cosets of possibly nonnormal lattices. -/
def quotientMap {P : NilpotentLieGroup.{w,vP}} {k l : ℕ}
    {X : FilteredNilmanifold N k} {Y : FilteredNilmanifold P l}
    (f : N.G →* P.G) (hf : ∀ g ∈ X.lattice, f g ∈ Y.lattice) :
    X.Quotient → Y.Quotient :=
  fun q => Quotient.liftOn' q (fun g : N.G => QuotientGroup.mk (f g)) (by
    intro g h hgh
    apply QuotientGroup.eq.mpr
    simpa only [map_mul, map_inv] using hf _ (QuotientGroup.leftRel_apply.mp hgh))

@[simp] theorem quotientMap_mk {P : NilpotentLieGroup.{w,vP}} {k l : ℕ}
    {X : FilteredNilmanifold N k} {Y : FilteredNilmanifold P l}
    (f : N.G →* P.G) (hf : ∀ g ∈ X.lattice, f g ∈ Y.lattice) (g : N.G) :
    quotientMap f hf (QuotientGroup.mk g) = QuotientGroup.mk (f g) :=
  rfl

/-- Truncating to a lower set retains exactly its intersection with the degree set. -/
def projectedDegreeSet (D : DegreeSet r) (S : LowerSet (Fin r → ℕ)) : DegreeSet r where
  indices := D.indices ∩ (S : Set _)
  downwardClosed := fun _ _ hab hb => ⟨D.downwardClosed hab hb.1, S.lower hab hb.2⟩
  bound := D.bound
  totalDegree_le := fun _ ha => D.totalDegree_le _ ha.1

private theorem projected_layer_zero {b : ComponentBases L} {q : ℕ}
    (S : LowerSet (Fin r → ℕ)) (G : GridModel b q (S : Set _))
    (α : Fin r → ℕ) (ha : α ∉ (projectedDegreeSet D S).indices) :
    G.filtration.layer α = ⊥ := by
  by_cases hD : α ∈ D.indices
  · have hS : α ∉ (S : Set (Fin r → ℕ)) := fun h => ha ⟨hD,h⟩
    apply bot_unique
    intro z hz
    obtain ⟨x, rfl⟩ := G.coordinates.surjective z
    rw [G.layer_coordinates, ite_eq_left hD] at hz
    have hx : x = 0 := by
      apply Subtype.ext
      funext a
      by_cases hh : index a ∈ (S : Set (Fin r → ℕ))
      · exact mem_supported.mp hz a (fun h => hS (S.lower h hh))
      · exact mem_supported.mp x.property a hh
    simp [hx]
  · exact G.filtration.trivial α hD

/-- The projected lattice and its observable can be used with the smaller degree set. -/
theorem project_adapted {b : ComponentBases L} {q : ℕ} {T : Set (Fin r → ℕ)}
    (S : LowerSet (Fin r → ℕ)) (hS : T = (S : Set _)) (G : GridModel b q T) (p : Trajectory L)
    {A : ℝ} {C : ℕ} (h : ControlledFiltration G.basis A C G.filtration) :
    ∃ (F : Filtration G.group (projectedDegreeSet D S)) (P : Trajectory F),
      ControlledFiltration G.basis A C F ∧
      ∀ (x : Fin r → ℝ) (y : supported L T),
        y.val = project L T (lift p x) → P.logPolynomial x = G.coordinates y := by
  subst T
  let F : Filtration G.group (projectedDegreeSet D S) :=
    ⟨G.filtration.layer, G.filtration.layer_zero, G.filtration.decreasing,
      projected_layer_zero S G, G.filtration.bracket_mem⟩
  obtain ⟨P, hP⟩ := realized_lift_adapted G p
  let P' : Trajectory F := ⟨P.coefficient, P.mem_layer⟩
  refine ⟨F, P', ⟨h.1,h.2.1,fun α ha => h.2.2 α ha.1⟩, ?_⟩
  intro x y hy
  change P.logPolynomial x = G.coordinates y
  rw [hP]
  exact congrArg G.coordinates (Subtype.ext hy.symm)


/-- Pull back an integral frequency to a maximal tagged layer. -/
theorem pullback_maximal_frequency {k : ℕ} {M : FilteredNilmanifold N k}
    {b : ComponentBases L} {q : ℕ} (G : GridModel b q Set.univ)
    (e : G.group.G →* N.G)
    (he : ∀ x : supported L Set.univ, e (G.expCoordinates x) = N.exp (evaluate L x.val))
    (hΓ : ∀ g ∈ G.space.lattice, e g ∈ M.lattice)
    (α : Fin r → ℕ) (hα : α ∈ D.indices)
    (hmax : ∀ β ∈ D.indices, α ≤ β → α = β)
    (η : L.layer α →ₗ[ℝ] ℝ) (F : M.Quotient → ℂ)
    (hF : HasVerticalFrequency M η F) :
    ∃ ι : G.filtration.layer α →ₗ[ℝ] L.layer α,
      (∀ z, (ι z : N.Algebra) = evaluate L (G.coordinates.symm z.val).val) ∧
      HasVerticalFrequency G.space (η.comp ι) (F ∘ quotientMap e hΓ) := by
  let A := (evaluate L).comp ((supported L Set.univ).subtype.comp G.coordinates.symm.toLinearMap)
  have ha : ∀ z : G.filtration.layer α, (G.coordinates.symm z.val).val ∈ tail L α := by
    intro z
    have hh := z.property
    rw [← G.coordinates.apply_symm_apply z.val, G.layer_coordinates, ite_eq_left hα] at hh
    exact hh
  let I : G.filtration.layer α →ₗ[ℝ] L.layer α :=
    (A.comp (G.filtration.layer α).subtype).codRestrict _ (fun z => evaluate_mem_layer α _ (ha z))
  refine ⟨I, fun _ => rfl, frequency e A I η F (quotientMap e hΓ) ?_ hΓ
    (quotientMap_mk e hΓ) (fun _ => rfl) ?_ hF⟩
  · intro z
    simpa [GridModel.expCoordinates, A] using he (G.coordinates.symm z)
  · intro z w
    obtain ⟨y, rfl⟩ := G.coordinates.surjective w
    have h := G.bracket_coordinates (G.coordinates.symm z.val) y
    rw [top_central α hmax _ (ha z), map_zero, G.coordinates.apply_symm_apply] at h
    apply G.coordinates.symm.injective
    exact (Subtype.ext h).trans (map_zero G.coordinates.symm).symm


end

end LocalUniformity.Graded
