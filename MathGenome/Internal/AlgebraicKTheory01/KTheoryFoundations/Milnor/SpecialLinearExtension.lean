import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Milnor.SpecialLinearExtension
import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Milnor.BruhatActions
import Mathlib.GroupTheory.FreeGroup.Basic

noncomputable section

universe u

namespace KTheoryFoundations.Milnor.SpecialLinearExtension

open KTheoryFoundations.Specs.Bruhat
open _root_.Specs.KTheoryFoundations.Milnor
open _root_.Specs.KTheoryFoundations.Milnor.BruhatActions
open _root_.Specs.KTheoryFoundations.Milnor.SpecialLinearExtension
open Monomial (Model Stage Coeff)
open Matrix

open private projectSL z_project pivotSL mem_pullback point_ext centralPoint Wmat
  padSL padSL_mul padSL_one pad_det from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Milnor.BruhatActions
open private upper_one from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Milnor.BruhatNormalForm

section WordActions

variable {S X Y : Type*}

/-- Intertwining generators suffices to intertwine their permutation representations. -/
private theorem intertwines_words (l : S → Equiv.Perm X) (r : S → Equiv.Perm Y)
    (f : X → Y) (h : ∀ s x, f (l s x) = r s (f x)) (w : FreeGroup S) (x : X) :
    f (FreeGroup.lift l w x) = FreeGroup.lift r w (f x) := by
  induction w generalizing x with
  | one => simp
  | of s => simpa using h s x
  | inv_of s ih =>
    simp only [map_inv, FreeGroup.lift_apply_of]
    apply (r s).injective
    rw [← h]
    simp [Equiv.Perm.inv_def]
  | mul w v hw hv =>
    simp only [map_mul, Equiv.Perm.mul_apply, hw, hv]

private def leftTranslation {G : Type*} [Group G] : G →* Equiv.Perm G where
  toFun := Equiv.mulLeft
  map_one' := Equiv.ext fun x => one_mul x
  map_mul' g h := Equiv.ext fun x => mul_assoc g h x

private def rightTranslation {G : Type*} [Group G] : G →* Equiv.Perm G where
  toFun g := Equiv.mulRight g⁻¹
  map_one' := Equiv.ext fun x => by simp
  map_mul' g h := Equiv.ext fun x => by
    change x * (g * h)⁻¹ = x * h⁻¹ * g⁻¹
    rw [_root_.mul_inv_rev, mul_assoc]

private theorem word_comp {G H : Type*} [Group G] [Group H]
    (h : G →* H) (f : S → G) :
    h.comp (FreeGroup.lift f) = FreeGroup.lift (h ∘ f) :=
  FreeGroup.ext_hom _ _ fun s => by simp

end WordActions

variable {F : Type u} [Field F] {n k : ℕ} {M : Model F n}

private theorem weight_matrix (m : Monomial F n) :
    m.matrix = Monomial.matrix (m.weight ∘ m.perm.symm) m.perm := by
  ext i j
  rw [Monomial.matrix_apply]
  change (if i = m.perm j then (m.weight j : F) else 0) = _
  by_cases h : i = m.perm j
  · subst i
    simp
  · simp [h]

private def monomialPerm : Monomial.Base F n →* Equiv.Perm (Fin n) where
  toFun x := x.prop.choose_spec.choose
  map_one' := by
    let x : Monomial.Base F n := 1
    have hx : (1 : Mat F n) = Monomial.matrix x.prop.choose x.prop.choose_spec.choose :=
      x.prop.choose_spec.choose_spec
    exact (Monomial.matrix_injective (hx.symm.trans Monomial.matrix_one.symm)).2
  map_mul' x y := by
    let dx := x.prop.choose
    let dy := y.prop.choose
    have hx : x.val.val = Monomial.matrix dx x.prop.choose_spec.choose := x.prop.choose_spec.choose_spec
    have hy : y.val.val = Monomial.matrix dy y.prop.choose_spec.choose := y.prop.choose_spec.choose_spec
    have hxy := (x * y).prop.choose_spec.choose_spec
    change x.val.val * y.val.val = _ at hxy
    rw [hx, hy, Monomial.matrix_mul] at hxy
    exact (Monomial.matrix_injective hxy).2.symm

private theorem monomialPerm_eq (x : Monomial.Base F n) (m : Monomial F n)
    (hx : x.val.val = m.matrix) : monomialPerm x = m.perm :=
  (Monomial.matrix_injective (x.prop.choose_spec.choose_spec.symm.trans
    (hx.trans (weight_matrix m)))).2

private abbrev DiagonalLift (M : Model F n) :=
  {d : M.specialSubgroup // ∃ w : Fin n → Fˣ,
    M.matrixOf d.val = (Monomial.diagonal w).matrix}

private def reflectionLift (roots : M.RootLaws) (t : Fˣ) (α : SimpleRoot n) :
    M.specialSubgroup :=
  ⟨M.W α.row α.col (rootNe α) t, roots.2.2.1 _ _ _ _⟩

private theorem reflectionLift_matrix (roots : M.RootLaws) (t : Fˣ) (α : SimpleRoot n) :
    M.matrixOf (reflectionLift roots t α).val = (α.w t).matrix :=
  (roots.1 _ _ _ _).trans (Wmat α t)

private def monomialGenerator (roots : M.RootLaws) (t : Fˣ) :
    DiagonalLift M ⊕ SimpleRoot n → M.specialSubgroup
  | .inl d => d.val
  | .inr α => reflectionLift roots t α

private theorem simpleSwaps_generate (n : ℕ) :
    Subgroup.closure (Set.range (SimpleRoot.swap : SimpleRoot n → _)) = ⊤ := by
  cases n with
  | zero =>
    apply top_unique
    intro σ _
    rw [Subsingleton.elim σ 1]
    exact Subgroup.one_mem _
  | succ n =>
    apply top_unique
    rw [← Subgroup.closure_eq_top_of_mclosure_eq_top (Equiv.Perm.mclosure_swap_castSucc_succ n)]
    apply Subgroup.closure_mono
    rintro σ ⟨i, rfl⟩
    exact ⟨⟨i.castSucc, i.succ, rfl⟩, rfl⟩

private theorem monomialWord_surjective (roots : M.RootLaws) (t : Fˣ) :
    Function.Surjective (FreeGroup.lift (monomialGenerator roots t)) := by
  let p := monomialPerm.comp (M.p.comp M.specialSubgroup.subtype)
  let f := FreeGroup.lift (monomialGenerator roots t)
  have full : (p.comp f).range = ⊤ := by
    apply top_unique
    rw [← simpleSwaps_generate n]
    apply (Subgroup.closure_le _).mpr
    rintro σ ⟨α, rfl⟩
    exact ⟨FreeGroup.of (.inr α), by
      simp only [MonoidHom.comp_apply, f, FreeGroup.lift_apply_of]
      exact monomialPerm_eq _ (α.w t) (reflectionLift_matrix roots t α)⟩
  intro d
  obtain ⟨w, hw⟩ := MonoidHom.range_eq_top.mp full (p d)
  let e := (f w)⁻¹ * d
  have he : p e = 1 := by
    change p (f w) = p d at hw
    simp [e, hw]
  have hd : ∃ w : Fin n → Fˣ, M.matrixOf e.val = (Monomial.diagonal w).matrix := by
    let x := M.p e.val
    refine ⟨x.prop.choose, ?_⟩
    change monomialPerm x = 1 at he
    have hx := x.prop.choose_spec.choose_spec
    change x.val.val = _
    rw [show x.prop.choose_spec.choose = 1 from he] at hx
    exact hx.trans (by
      ext i j
      change _ = if i = j then (x.prop.choose j : F) else 0
      rw [Monomial.matrix_apply]
      by_cases hij : i = j <;> simp_all)
  refine ⟨w * FreeGroup.of (.inl ⟨e, hd⟩), ?_⟩
  simp only [map_mul, FreeGroup.lift_apply_of, monomialGenerator]
  exact mul_inv_cancel_left (f w) d

private def monomialPoint (d : M.specialSubgroup) : Pullback M := by
  refine ⟨⟨projectSL M d, d⟩, ?_⟩
  obtain ⟨w, σ, hw⟩ := (M.p d.val).prop
  let m : Monomial F n := ⟨σ, w ∘ σ⟩
  have hm : M.matrixOf d.val = m.matrix := by
    rw [weight_matrix m]
    exact hw.trans (congrArg (fun v => Monomial.matrix v σ)
      (funext fun i => by simp [m]))
  exact ⟨m, hm, 1, 1, upper_one, upper_one, by
    change M.matrixOf d.val = _
    simpa only [one_mul, mul_one] using hm⟩

private theorem liftMonomial (m : Monomial F n) (hm : m.matrix.det = 1) :
    ∃ d : M.specialSubgroup, projectSL M d = (⟨m.matrix, hm⟩ : SL F n) := by
  let g : SL F n := ⟨m.matrix, hm⟩
  let y : Monomial.Base F n := ⟨Matrix.SpecialLinearGroup.toGL g,
    ⟨m.weight ∘ m.perm.symm, m.perm, weight_matrix m⟩⟩
  obtain ⟨d, hd⟩ := M.extension.rightHom_surjective y
  have hdet : d ∈ M.specialSubgroup := by
    apply MonoidHom.mem_ker.mpr
    change Monomial.determinant (M.p d) = 1
    rw [hd]
    exact Matrix.SpecialLinearGroup.coeToGL_det g
  exact ⟨⟨d, hdet⟩, by
    apply Subtype.ext
    exact congrArg (fun x : Monomial.Base F n => x.val.val) hd⟩

private def monomialLabel (M : Model F n) :
    DiagonalLift M ⊕ SimpleRoot n → Generator M
  | .inl d => .diagonal d.val d.prop
  | .inr α => .reflection α

private theorem matrixWord_surjective (roots : M.RootLaws) (t : Fˣ)
    (s : SimpleRoot n → SL F n) (hs : ∀ α, (s α : Mat F n) = (α.w t).matrix) :
    Function.Surjective (FreeGroup.lift (generatorMatrix (M := M) s)) := by
  let f := FreeGroup.lift (generatorMatrix (M := M) s)
  have he : f.comp (FreeGroup.map (monomialLabel M)) =
      (projectSL M).comp (FreeGroup.lift (monomialGenerator roots t)) := by
    apply FreeGroup.ext_hom
    intro a
    simp only [MonoidHom.comp_apply, FreeGroup.map.of, f, FreeGroup.lift_apply_of]
    rcases a with d | α
    · rfl
    · exact Subtype.ext ((hs α).trans (reflectionLift_matrix roots t α).symm)
  intro g
  let m := (KTheoryFoundations.Bruhat.p g).val
  have hm := (KTheoryFoundations.Bruhat.p g).prop
  obtain ⟨a, b, hg⟩ := (KTheoryFoundations.Bruhat.cell_iff_group_factorization g m hm).mp
    (KTheoryFoundations.Bruhat.p_cell g)
  obtain ⟨d, hd⟩ := liftMonomial (M := M) m hm
  obtain ⟨w, hw⟩ := monomialWord_surjective roots t d
  refine ⟨FreeGroup.of (.upper a.val a.prop) * FreeGroup.map (monomialLabel M) w *
    FreeGroup.of (.upper b.val b.prop), ?_⟩
  have hmid : f (FreeGroup.map (monomialLabel M) w) = projectSL M d :=
    (congrArg (fun h : FreeGroup (DiagonalLift M ⊕ SimpleRoot n) →* SL F n => h w) he).trans
      (congrArg (projectSL M) hw)
  change f _ = g
  rw [map_mul, map_mul, hmid, hd, hg]
  simp [f, generatorMatrix]

section Finite

variable (A : Actions M)

private abbrev leftWord := FreeGroup.lift A.left
private abbrev rightWord := FreeGroup.lift A.right
private abbrev leftMatrixWord := FreeGroup.lift (generatorMatrix (M := M) A.leftSwap)
private abbrev rightMatrixWord := FreeGroup.lift (fun s => (generatorMatrix (M := M) A.rightSwap s)⁻¹)
private abbrev Cover := (leftWord A).range
private abbrev fromWord : FreeGroup (Generator M) →* Cover A := (leftWord A).rangeRestrict

private def origin : Pullback M := monomialPoint (1 : M.specialSubgroup)

private theorem origin_first : (origin (M := M)).val.1 = 1 := map_one (projectSL M)

private theorem leftWord_matrix (w : FreeGroup (Generator M)) (x : Pullback M) :
    (leftWord A w x).val.1 = leftMatrixWord A w * x.val.1 := by
  change _ = leftTranslation (leftMatrixWord A w) x.val.1
  rw [← MonoidHom.comp_apply, word_comp]
  exact intertwines_words A.left _ (fun x => x.val.1) A.left_matrix w x

private theorem rightWord_matrix (w : FreeGroup (Generator M)) (x : Pullback M) :
    (rightWord A w x).val.1 = x.val.1 * (rightMatrixWord A w)⁻¹ := by
  change _ = rightTranslation (rightMatrixWord A w) x.val.1
  rw [← MonoidHom.comp_apply, word_comp]
  apply intertwines_words A.right _ (fun x => x.val.1) _ w x
  intro s x
  rw [A.right_matrix]
  change _ = x.val.1 * ((generatorMatrix (M := M) A.rightSwap s)⁻¹)⁻¹
  rw [inv_inv]

private theorem rightMatrixWord_surjective (roots : M.RootLaws) :
    Function.Surjective (rightMatrixWord A) := by
  have e : (rightMatrixWord A).range = (FreeGroup.lift (generatorMatrix (M := M) A.rightSwap)).range := by
    apply le_antisymm
    · rw [FreeGroup.range_lift_eq_closure]
      apply (Subgroup.closure_le _).mpr
      rintro _ ⟨s, rfl⟩
      exact ⟨(FreeGroup.of s)⁻¹, by simp⟩
    · rw [FreeGroup.range_lift_eq_closure]
      apply (Subgroup.closure_le _).mpr
      rintro _ ⟨s, rfl⟩
      exact ⟨(FreeGroup.of s)⁻¹, by simp⟩
  exact MonoidHom.range_eq_top.mp
    (e.trans (MonoidHom.range_eq_top.mpr (matrixWord_surjective roots (-1) _ A.rightSwap_matrix)))

private theorem fiber_ratio {x y : Pullback M} (e : x.val.1 = y.val.1) :
    ∃ z : Coeff F, M.extension.inl z * x.val.2.val = y.val.2.val := by
  have hp : projectSL M x.val.2 = projectSL M y.val.2 :=
    ((mem_pullback M x.val).mp x.prop).trans
      ((congrArg pivotSL e).trans ((mem_pullback M y.val).mp y.prop).symm)
  have h : M.p x.val.2.val = M.p y.val.2.val := by
    apply Subtype.ext
    apply Units.ext
    exact congrArg (fun g : SL F n => (g : Mat F n)) hp
  have hker : y.val.2.val * x.val.2.val⁻¹ ∈ M.p.ker :=
    MonoidHom.mem_ker.mpr (by simp [h])
  rw [← M.extension.range_inl_eq_ker_rightHom] at hker
  obtain ⟨z, ez⟩ := hker
  exact ⟨z, by rw [ez, inv_mul_cancel_right]⟩

private theorem center_commute (central : M.extension.inl.range ≤ Subgroup.center M.E)
    (z : Coeff F) (d : M.E) :
    d * M.extension.inl z = M.extension.inl z * d :=
  Subgroup.mem_center_iff.mp (central ⟨z, rfl⟩) d

private theorem left_central_right (central : M.extension.inl.range ≤ Subgroup.center M.E)
    (z : Coeff F) : A.left (.central z.toAdd) = A.right (.central z.toAdd) := by
  ext x
  apply point_ext
  · rw [A.left_matrix, A.right_matrix]
    change 1 * x.val.1 = x.val.1 * 1
    simp
  · rw [A.left_central, A.right_central]
    exact (center_commute central z _).symm

private theorem right_reaches (roots : M.RootLaws)
    (central : M.extension.inl.range ≤ Subgroup.center M.E) (x : Pullback M) :
    ∃ w, rightWord A w (origin (M := M)) = x := by
  obtain ⟨w, hw⟩ := rightMatrixWord_surjective A roots x.val.1⁻¹
  obtain ⟨z, hz⟩ := fiber_ratio (x := rightWord A w (origin (M := M))) (y := x)
    (by rw [rightWord_matrix, origin_first, hw, inv_inv, one_mul])
  refine ⟨FreeGroup.of (.central z.toAdd) * w, ?_⟩
  simp only [rightWord, map_mul, Equiv.Perm.mul_apply, FreeGroup.lift_apply_of]
  rw [← left_central_right A central]
  apply point_ext
  · rw [A.left_matrix]
    change 1 * _ = _
    rw [one_mul]
    rw [rightWord_matrix, origin_first, hw, inv_inv, one_mul]
  · exact (A.left_central _ _).trans hz

private theorem left_commutes_words (f : Cover A) (w : FreeGroup (Generator M)) (x : Pullback M) :
    f.val (rightWord A w x) = rightWord A w (f.val x) := by
  obtain ⟨v, rfl⟩ := (leftWord A).rangeRestrict_surjective f
  have h (t : Generator M) (x : Pullback M) :
      leftWord A v (A.right t x) = A.right t (leftWord A v x) :=
    (intertwines_words A.left A.left (A.right t) (fun s x => (A.commute s t x).symm) v x).symm
  exact intertwines_words A.right A.right (leftWord A v) h w x

private theorem cover_ext (roots : M.RootLaws)
    (central : M.extension.inl.range ≤ Subgroup.center M.E) {f g : Cover A}
    (h : f.val (origin (M := M)) = g.val (origin (M := M))) : f = g := by
  apply Subtype.ext
  ext x
  obtain ⟨w, rfl⟩ := right_reaches A roots central x
  exact (left_commutes_words A f w _).trans
    ((congrArg (rightWord A w) h).trans (left_commutes_words A g w _).symm)

private def projection : Cover A →* SL F n :=
  (fromWord A).liftOfSurjective (leftWord A).rangeRestrict_surjective
    ⟨leftMatrixWord A, by
      intro w hw
      have h := congrArg (fun f : Cover A => (f.val (origin (M := M))).val.1) hw
      change (leftWord A w (origin (M := M))).val.1 = (origin (M := M)).val.1 at h
      rw [leftWord_matrix, origin_first, mul_one] at h
      exact MonoidHom.mem_ker.mpr h⟩

private theorem projection_word (w : FreeGroup (Generator M)) :
    projection A (fromWord A w) = leftMatrixWord A w := by
  simp [projection]

private theorem projection_eval (f : Cover A) (x : Pullback M) :
    (f.val x).val.1 = projection A f * x.val.1 := by
  obtain ⟨w, rfl⟩ := (leftWord A).rangeRestrict_surjective f
  exact (leftWord_matrix A w x).trans (by rw [projection_word])

private def centralPerm (z : Coeff F) : Cover A :=
  ⟨A.left (.central z.toAdd), ⟨FreeGroup.of (.central z.toAdd), FreeGroup.lift_apply_of⟩⟩

private def centerInclusion : Coeff F →* Cover A where
  toFun := centralPerm A
  map_one' := by
    apply Subtype.ext
    ext x
    change A.left (.central (1 : Coeff F).toAdd) x = x
    apply point_ext
    · simpa [generatorMatrix] using A.left_matrix (.central (1 : Coeff F).toAdd) x
    · rw [A.left_central]
      exact (congrArg (· * x.val.2.val) (map_one M.extension.inl)).trans (one_mul _)
  map_mul' z w := by
    apply Subtype.ext
    ext x
    change A.left (.central (z*w).toAdd) x =
      A.left (.central z.toAdd) (A.left (.central w.toAdd) x)
    apply point_ext
    · simp only [A.left_matrix, generatorMatrix, one_mul]
    · rw [A.left_central, A.left_central, A.left_central]
      change M.extension.inl (z*w) * _ = M.extension.inl z * (M.extension.inl w * _)
      rw [map_mul, mul_assoc]

private theorem centerInclusion_eval (z : Coeff F) (x : Pullback M) :
    ((centerInclusion A z).val x).val.2.val = M.extension.inl z * x.val.2.val :=
  A.left_central z.toAdd x

private theorem centerInclusion_injective : Function.Injective (centerInclusion A) := by
  intro z w h
  have e := congrArg (fun f : Cover A => (f.val (origin (M := M))).val.2.val) h
  change ((centerInclusion A z).val origin).val.2.val =
    ((centerInclusion A w).val origin).val.2.val at e
  rw [centerInclusion_eval, centerInclusion_eval] at e
  change M.extension.inl z * 1 = M.extension.inl w * 1 at e
  rw [mul_one, mul_one] at e
  exact M.extension.inl_injective e

private theorem centerInclusion_projection (z : Coeff F) :
    projection A (centerInclusion A z) = 1 := by
  change projection A (fromWord A (FreeGroup.of (.central z.toAdd))) = 1
  rw [projection_word, FreeGroup.lift_apply_of]
  rfl

private theorem centerInclusion_central (central : M.extension.inl.range ≤ Subgroup.center M.E) :
    (centerInclusion A).range ≤ Subgroup.center (Cover A) := by
  rintro _ ⟨z, rfl⟩
  apply Subgroup.mem_center_iff.mpr
  intro f
  apply Subtype.ext
  ext x
  change f.val (A.left (.central z.toAdd) x) = A.left (.central z.toAdd) (f.val x)
  rw [left_central_right A central]
  simpa only [rightWord, FreeGroup.lift_apply_of] using
    left_commutes_words A f (FreeGroup.of (.central z.toAdd)) x

private def finiteGroupExtension (roots : M.RootLaws)
    (central : M.extension.inl.range ≤ Subgroup.center M.E) :
    GroupExtension (Coeff F) (Cover A) (SL F n) where
  inl := centerInclusion A
  rightHom := projection A
  inl_injective := centerInclusion_injective A
  rightHom_surjective := by
    intro g
    obtain ⟨w, hw⟩ := matrixWord_surjective roots 1 _ A.leftSwap_matrix g
    exact ⟨fromWord A w, (projection_word A w).trans hw⟩
  range_inl_eq_ker_rightHom := by
    ext f
    constructor
    · rintro ⟨z, rfl⟩
      exact MonoidHom.mem_ker.mpr (centerInclusion_projection A z)
    · intro hf
      have h : (f.val (origin (M := M))).val.1 = 1 := by
        rw [projection_eval, MonoidHom.mem_ker.mp hf, origin_first, mul_one]
      obtain ⟨z, hz⟩ := fiber_ratio (x := origin (M := M)) (y := f.val (origin (M := M)))
        (origin_first.trans h.symm)
      exact ⟨z, cover_ext A roots central (point_ext M
        (by rw [projection_eval, centerInclusion_projection, origin_first, mul_one, h])
        ((centerInclusion_eval A z _).trans hz))⟩

private theorem left_reaches (roots : M.RootLaws)
    (central : M.extension.inl.range ≤ Subgroup.center M.E) (x : Pullback M) :
    ∃ f : Cover A, f.val (origin (M := M)) = x := by
  obtain ⟨f, hf⟩ := (finiteGroupExtension A roots central).rightHom_surjective x.val.1
  have hf' : projection A f = x.val.1 := hf
  obtain ⟨z, hz⟩ := fiber_ratio (x := f.val origin) (y := x)
    (by rw [projection_eval, origin_first, mul_one, hf'])
  refine ⟨centerInclusion A z * f, point_ext M ?_ ?_⟩
  · rw [projection_eval, map_mul, centerInclusion_projection, one_mul, origin_first, mul_one, hf']
  · exact (centerInclusion_eval A z _).trans hz

private abbrev liftMonomialWord (roots : M.RootLaws) := FreeGroup.lift (monomialGenerator roots 1)

private abbrev monomialCoverWord : FreeGroup (DiagonalLift M ⊕ SimpleRoot n) →* Cover A :=
  (fromWord A).comp (FreeGroup.map (monomialLabel M))

private theorem monomialCoverWord_eval (roots : M.RootLaws)
    (w : FreeGroup (DiagonalLift M ⊕ SimpleRoot n)) (d : M.specialSubgroup) :
    (monomialCoverWord A w).val (monomialPoint d) =
      monomialPoint (liftMonomialWord roots w * d) := by
  change ((leftWord A).comp (FreeGroup.map (monomialLabel M))) w (monomialPoint d) =
    monomialPoint ((leftTranslation.comp (liftMonomialWord roots)) w d)
  have eq : (leftWord A).comp (FreeGroup.map (monomialLabel M)) =
      FreeGroup.lift (A.left ∘ monomialLabel M) :=
    FreeGroup.ext_hom _ _ fun s => by simp
  rw [eq, word_comp]
  symm
  apply intertwines_words _ _ monomialPoint _ w d
  intro s x
  symm
  cases s with
  | inl e =>
    apply point_ext M
    · change (A.left (.diagonal e.val e.prop) (monomialPoint x)).val.1 =
        projectSL M (e.val * x)
      rw [A.left_matrix, map_mul]
      rfl
    · exact congrArg Subtype.val (A.left_diagonal e.val e.prop (monomialPoint x))
  | inr α =>
    apply point_ext M
    · change (A.left (.reflection α) (monomialPoint x)).val.1 =
        projectSL M (reflectionLift roots 1 α * x)
      rw [A.left_matrix, map_mul]
      apply congrArg (· * projectSL M x)
      exact Subtype.ext ((A.leftSwap_matrix α).trans (reflectionLift_matrix roots 1 α).symm)
    · let m := (monomialPoint x).prop.choose
      have he : M.matrixOf x.val = m.matrix := (monomialPoint x).prop.choose_spec.1
      have hc : LeftCoordinate α ((monomialPoint x).val.1 : Mat F n) m 0 := by
        refine ⟨1, 1, upper_one, upper_one, ?_, ?_⟩
        · change M.matrixOf x.val = 1 * m.matrix * 1
          simpa only [one_mul, mul_one] using he
        · simp [Matrix.one_apply_ne (rootNe α)]
      change (A.left (.reflection α) (monomialPoint x)).val.2.val = _
      rw [A.left_reflection α _ m 0 he hc]
      simp [leftFactor]
      rfl

private def monomialInclusion (roots : M.RootLaws)
    (central : M.extension.inl.range ≤ Subgroup.center M.E) :
    M.specialSubgroup →* Cover A :=
  (liftMonomialWord roots).liftOfSurjective (monomialWord_surjective roots 1)
    ⟨monomialCoverWord A, by
      intro w hw
      apply MonoidHom.mem_ker.mpr
      apply cover_ext A roots central
      change (monomialCoverWord A w).val (monomialPoint 1) = monomialPoint 1
      rw [monomialCoverWord_eval A roots, MonoidHom.mem_ker.mp hw, mul_one]⟩

private theorem monomialInclusion_eval (roots : M.RootLaws)
    (central : M.extension.inl.range ≤ Subgroup.center M.E) (d : M.specialSubgroup) :
    (monomialInclusion A roots central d).val (origin (M := M)) = monomialPoint d := by
  obtain ⟨w, rfl⟩ := monomialWord_surjective roots 1 d
  rw [monomialInclusion, MonoidHom.liftOfRightInverse_comp_apply, origin,
    monomialCoverWord_eval A roots, mul_one]

private theorem monomialInclusion_projection (roots : M.RootLaws)
    (central : M.extension.inl.range ≤ Subgroup.center M.E) (d : M.specialSubgroup) :
    projection A (monomialInclusion A roots central d) = projectSL M d := by
  have h := congrArg (fun x : Pullback M => x.val.1) (monomialInclusion_eval A roots central d)
  change ((monomialInclusion A roots central d).val origin).val.1 = projectSL M d at h
  rwa [projection_eval, origin_first, mul_one] at h

private def finiteExtension (roots : M.RootLaws)
    (central : M.extension.inl.range ≤ Subgroup.center M.E) : FiniteExtension M where
  cover := Cover A
  group := inferInstance
  extension := finiteGroupExtension A roots central
  central := centerInclusion_central A central
  monomial := monomialInclusion A roots central
  monomial_injective := by
    intro d e h
    have he := congrArg (fun f : Cover A => f.val (origin (M := M))) h
    change (monomialInclusion A roots central d).val origin =
      (monomialInclusion A roots central e).val origin at he
    rw [monomialInclusion_eval, monomialInclusion_eval] at he
    exact congrArg (fun x : Pullback M => x.val.2) he
  monomial_projection := monomialInclusion_projection A roots central
  monomial_center := by
    intro z
    refine ⟨centralPoint M z.toAdd, rfl, ?_⟩
    change monomialInclusion A roots central (centralPoint M z.toAdd) = centerInclusion A z
    apply cover_ext A roots central
    rw [monomialInclusion_eval]
    apply point_ext M
    · rw [projection_eval, centerInclusion_projection, origin_first, mul_one]
      apply Subtype.ext
      exact z_project M z.toAdd
    · rw [centerInclusion_eval]
      change M.extension.inl z = M.extension.inl z * 1
      rw [mul_one]
  monomial_range := by
    intro f
    rintro ⟨m, hm⟩
    change (projection A f : Mat F n) = m.matrix at hm
    let x := f.val (origin (M := M))
    have hx : x.val.1 = projection A f := by
      change (f.val origin).val.1 = _
      rw [projection_eval, origin_first, mul_one]
    have hc : Cell (x.val.1 : Mat F n) m :=
      ⟨1, 1, upper_one, upper_one, by simpa only [hx, one_mul, mul_one] using hm⟩
    have hp : M.matrixOf x.val.2.val = m.matrix :=
      (KTheoryFoundations.BruhatActions.pullbackCriterion M x.val.1 x.val.2 m hc).mp x.prop
    refine ⟨x.val.2, cover_ext A roots central ?_⟩
    change (monomialInclusion A roots central x.val.2).val origin = x
    rw [monomialInclusion_eval]
    exact point_ext M (Subtype.ext (hp.trans (hm.symm.trans (congrArg (fun g : SL F n => (g : Mat F n)) hx).symm))) rfl

end Finite

section Padding

private def blockSL (h : n ≤ k) : SL F n →* SL F k :=
  ⟨⟨padSL h, padSL_one h⟩, padSL_mul h⟩

private theorem blockSL_toGL (h : n ≤ k) (g : SL F n) :
    Matrix.SpecialLinearGroup.toGL (blockSL h g) =
      KTheoryFoundations.Specs.StableLinear.blockGL h (Matrix.SpecialLinearGroup.toGL g) := by
  apply Units.ext
  ext i j
  exact (ALG02GroupTheory.Extensions.StableSteinberg.blockGL_apply h
    (Matrix.SpecialLinearGroup.toGL g) i j).symm

private theorem blockSL_self (g : SL F n) : blockSL le_rfl g = g := by
  apply Matrix.SpecialLinearGroup.toGL_injective
  rw [blockSL_toGL]
  exact DirectedSystem.map_self'
    (fun (_ _ : ℕ) h => KTheoryFoundations.Specs.StableLinear.blockGL (R := F) h) _

private theorem blockSL_comp {l : ℕ} (h : n ≤ k) (h' : k ≤ l) (g : SL F n) :
    blockSL h' (blockSL h g) = blockSL (h.trans h') g := by
  apply Matrix.SpecialLinearGroup.toGL_injective
  rw [blockSL_toGL, blockSL_toGL, blockSL_toGL]
  exact DirectedSystem.map_map'
    (fun (_ _ : ℕ) s => KTheoryFoundations.Specs.StableLinear.blockGL (R := F) s) h h' _

variable {N : Model F k} {A : Actions M} {B : Actions N}
variable {h : n ≤ k} {b : M.E →* N.E} (compatible : BlockCompatible A B h b)

private abbrev pointMap := compatible.choose

private theorem pointMap_first (x : Pullback M) :
    (pointMap compatible x).val.1 = blockSL h x.val.1 :=
  Subtype.ext (compatible.choose_spec.2.1 x).1

private theorem pointMap_second (x : Pullback M) :
    (pointMap compatible x).val.2.val = b x.val.2.val :=
  (compatible.choose_spec.2.1 x).2

private theorem pointMap_origin : pointMap compatible (origin (M := M)) = origin (M := N) := by
  apply point_ext N
  · rw [pointMap_first, origin_first, map_one, origin_first]
  · rw [pointMap_second]
    exact map_one b

private theorem pointMap_monomial
    (hm : ∀ x, N.matrixOf (b x) = padMatrix (M.matrixOf x) h)
    (d : M.specialSubgroup) (e : N.specialSubgroup) (he : e.val = b d.val) :
    pointMap compatible (monomialPoint d) = monomialPoint e := by
  apply point_ext N
  · rw [pointMap_first]
    apply Subtype.ext
    change padMatrix (M.matrixOf d.val) h = N.matrixOf e.val
    rw [he, hm]
  · exact (pointMap_second compatible (monomialPoint d)).trans he.symm

private def padLabel (s : Generator M) : Generator N := (compatible.choose_spec.2.2.1 s).choose

private theorem paddedLabel (s : Generator M) : PaddedGenerator h b s (padLabel compatible s) :=
  (compatible.choose_spec.2.2.1 s).choose_spec

private abbrev paddedWord : FreeGroup (Generator M) →* Cover B :=
  (fromWord B).comp (FreeGroup.map (padLabel compatible))

private theorem paddedWord_intertwines (w : FreeGroup (Generator M)) (x : Pullback M) :
    (paddedWord compatible w).val (pointMap compatible x) =
      pointMap compatible ((fromWord A w).val x) := by
  have e : (leftWord B).comp (FreeGroup.map (padLabel compatible)) =
      FreeGroup.lift (B.left ∘ padLabel compatible) :=
    FreeGroup.ext_hom _ _ fun s => by simp
  change (((leftWord B).comp (FreeGroup.map (padLabel compatible))) w)
    (pointMap compatible x) = _
  rw [e]
  exact (intertwines_words A.left _ (pointMap compatible)
    (fun s x => (compatible.choose_spec.2.2.2 s _ (paddedLabel compatible s) x).1) w x).symm

/-- A relation among the smaller generators fixes the padded identity point.
Simple transitivity in the larger group turns this into a relation there. -/
private def coverStep (roots : N.RootLaws)
    (central : N.extension.inl.range ≤ Subgroup.center N.E) : Cover A →* Cover B :=
  (fromWord A).liftOfSurjective (leftWord A).rangeRestrict_surjective
    ⟨paddedWord compatible, by
      intro w hw
      have hw' := MonoidHom.mem_ker.mp hw
      apply MonoidHom.mem_ker.mpr
      apply cover_ext B roots central
      rw [← pointMap_origin compatible, paddedWord_intertwines, hw']
      rfl⟩

private theorem coverStep_eval (roots : N.RootLaws)
    (central : N.extension.inl.range ≤ Subgroup.center N.E)
    (f : Cover A) (x : Pullback M) :
    (coverStep compatible roots central f).val (pointMap compatible x) =
      pointMap compatible (f.val x) := by
  obtain ⟨w, rfl⟩ := (leftWord A).rangeRestrict_surjective f
  rw [coverStep, MonoidHom.liftOfRightInverse_comp_apply]
  exact paddedWord_intertwines compatible w x

private theorem coverStep_origin (roots : N.RootLaws)
    (central : N.extension.inl.range ≤ Subgroup.center N.E) (f : Cover A) :
    (coverStep compatible roots central f).val (origin (M := N)) =
      pointMap compatible (f.val (origin (M := M))) := by
  rw [← pointMap_origin compatible, coverStep_eval]

private theorem coverStep_projection (roots : N.RootLaws)
    (central : N.extension.inl.range ≤ Subgroup.center N.E) (f : Cover A) :
    projection B (coverStep compatible roots central f) = blockSL h (projection A f) := by
  have e := congrArg (fun x : Pullback N => x.val.1) (coverStep_origin compatible roots central f)
  change ((coverStep compatible roots central f).val origin).val.1 =
    (pointMap compatible (f.val origin)).val.1 at e
  simpa only [projection_eval, pointMap_first, origin_first, mul_one] using e

private theorem coverStep_center (roots : N.RootLaws)
    (central : N.extension.inl.range ≤ Subgroup.center N.E)
    (hb : ∀ z : Coeff F, b (M.extension.inl z) = N.extension.inl z) (z : Coeff F) :
    coverStep compatible roots central (centerInclusion A z) = centerInclusion B z := by
  apply cover_ext B roots central
  rw [coverStep_origin]
  apply point_ext N
  · rw [pointMap_first, projection_eval A, projection_eval B, centerInclusion_projection,
      centerInclusion_projection, origin_first, origin_first, mul_one, mul_one, map_one]
  · rw [pointMap_second, centerInclusion_eval, centerInclusion_eval, map_mul, hb]
    change N.extension.inl z * b 1 = N.extension.inl z * 1
    rw [map_one]

private theorem coverStep_generator (roots : N.RootLaws)
    (central : N.extension.inl.range ≤ Subgroup.center N.E) (s : Generator M) (t : Generator N)
    (padded : PaddedGenerator h b s t) (f : Cover A) (hf : f.val = A.left s) :
    (coverStep compatible roots central f).val = B.left t := by
  let g : Cover B := fromWord B (FreeGroup.of t)
  have hg : g.val = B.left t := FreeGroup.lift_apply_of
  change _ = B.left t
  rw [← hg]
  apply congrArg Subtype.val
  apply cover_ext B roots central
  rw [coverStep_origin, hf, hg, ← pointMap_origin compatible]
  exact (compatible.choose_spec.2.2.2 s t padded _).1

end Padding

section Tower

variable {models : ∀ n : Stage, Model F n}
variable {maps : ∀ (n k : Stage), n ≤ k → (models n).E →* (models k).E}
variable (compat : Monomial.Compatible models maps)
variable (actions : ∀ n, Actions (models n))
variable (roots : ∀ n, (models n).RootLaws)
variable (central : ∀ n, (models n).extension.inl.range ≤ Subgroup.center (models n).E)
variable (padding : ∀ n k h, BlockCompatible (actions n) (actions k) h (maps n k h))

private abbrev step (n k : Stage) (h : n ≤ k) : Cover (actions n) →* Cover (actions k) :=
  coverStep (padding n k h) (roots k) (central k)

private def tower : Tower models maps where
  finite n := finiteExtension (actions n) (roots n) (central n)
  block _ _ h := blockSL h
  step := step actions roots central padding
  baseSystem := ⟨fun _ g => blockSL_self g, fun _ _ _ h h' g => blockSL_comp h h' g⟩
  coverSystem := by
    constructor
    · intro n f
      change Cover (actions n) at f
      change step actions roots central padding n n le_rfl f = f
      apply cover_ext (actions n) (roots n) (central n)
      rw [coverStep_origin (padding n n le_rfl)]
      apply point_ext (models n)
      · rw [pointMap_first, blockSL_self]
      · exact (pointMap_second (padding n n le_rfl) _).trans (compat.1 n _)
    · intro l k n hnk hkl f
      change Cover (actions n) at f
      change step actions roots central padding k l hkl (step actions roots central padding n k hnk f) =
        step actions roots central padding n l (hnk.trans hkl) f
      apply cover_ext (actions l) (roots l) (central l)
      rw [coverStep_origin (padding k l hkl), coverStep_origin (padding n k hnk),
        coverStep_origin (padding n l (hnk.trans hkl))]
      apply point_ext (models l)
      · rw [pointMap_first, pointMap_first, pointMap_first, blockSL_comp]
      · rw [pointMap_second, pointMap_second, pointMap_second]
        exact compat.2.1 n k l hnk hkl _
  block_matrix _ _ _ _ := rfl
  step_projection n k h := coverStep_projection (padding n k h) (roots k) (central k)
  step_center n k h := coverStep_center (padding n k h) (roots k) (central k)
    (fun z => compat.2.2.2.1 n k h z.toAdd)
  step_monomial := by
    intro n k h d e he
    change step actions roots central padding n k h
      (monomialInclusion (actions n) (roots n) (central n) d) =
        monomialInclusion (actions k) (roots k) (central k) e
    apply cover_ext (actions k) (roots k) (central k)
    rw [coverStep_origin, monomialInclusion_eval, monomialInclusion_eval]
    refine pointMap_monomial (padding n k h) (fun x => ?_) d e he
    change ((models k).p (maps n k h x)).val.val = _
    rw [compat.2.2.2.2.2.2 n k h x]
    ext i j
    exact ALG02GroupTheory.Extensions.StableSteinberg.blockGL_apply h _ i j

private theorem realizesActions : (tower compat actions roots central padding).RealizesActions actions := by
  refine ⟨fun n => origin (M := models n), fun n => MulEquiv.refl _, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro n
    exact Prod.ext origin_first rfl
  · intro n x
    obtain ⟨f, hf⟩ := left_reaches (actions n) (roots n) (central n) x
    exact ⟨f, hf, fun g hg => cover_ext (actions n) (roots n) (central n) (hg.trans hf.symm)⟩
  · intro n x
    obtain ⟨w, hw⟩ := right_reaches (actions n) (roots n) (central n) x
    exact ⟨(rightWord (actions n)).rangeRestrict w, hw⟩
  · intro n f x
    exact projection_eval (actions n) f x
  · intros
    rfl
  · intro n d
    exact congrArg Subtype.val (monomialInclusion_eval (actions n) (roots n) (central n) d)
  · intro n k h s t hs f hf
    exact coverStep_generator (padding n k h) (roots k) (central k) s t hs f hf

end Tower

section Stable

variable {models : ∀ n : Stage, Model F n}
variable {maps : ∀ (n k : Stage), n ≤ k → (models n).E →* (models k).E}
variable (T : Tower models maps)

private def baseInclusion (n : Stage) : SL F n →* T.StableSL :=
  ⟨⟨T.baseAt n, (DirectLimit.one_def (f := T.block) n).symm⟩,
    fun x y => (DirectLimit.mul_def (f := T.block) n x y).symm⟩

private def coverInclusion (n : Stage) : (T.finite n).cover →* T.StableCover :=
  ⟨⟨T.coverAt n, (DirectLimit.one_def (f := T.step) n).symm⟩,
    fun x y => (DirectLimit.mul_def (f := T.step) n x y).symm⟩

private theorem stableProjection_compatible (n k : Stage) (h : n ≤ k) (x : (T.finite n).cover) :
    baseInclusion T n ((T.finite n).extension.rightHom x) =
      baseInclusion T k ((T.finite k).extension.rightHom (T.step n k h x)) := by
  rw [T.step_projection]
  exact DirectLimit.eq_of_le (f := T.block) ⟨n, (T.finite n).extension.rightHom x⟩ k h

private def stableProjection : T.StableCover →* T.StableSL where
  toFun := DirectLimit.lift T.step
    (fun n => (baseInclusion T n).comp (T.finite n).extension.rightHom)
    (stableProjection_compatible T)
  map_one' := DirectLimit.lift_one _ _
  map_mul' := DirectLimit.lift_mul _ _

open KTheoryFoundations.Specs.StableLinear (StableGL blockGL ofFinite)

private theorem block_toGL (n k : Stage) (h : n ≤ k) (g : SL F n) :
    Matrix.SpecialLinearGroup.toGL (T.block n k h g) = blockGL h (Matrix.SpecialLinearGroup.toGL g) := by
  rw [← blockSL_toGL h g]
  exact congrArg Matrix.SpecialLinearGroup.toGL (Subtype.ext (T.block_matrix n k h g))

/-- The transition homomorphisms of the central extensions are embeddings. -/
theorem towerStep_injective (n k : Stage) (h : n ≤ k) : Function.Injective (T.step n k h) := by
  apply (injective_iff_map_eq_one _).mpr
  intro x hx
  have hp := T.step_projection n k h x
  rw [hx, map_one] at hp
  have hker : x ∈ (T.finite n).extension.rightHom.ker := by
    apply MonoidHom.mem_ker.mpr
    apply Matrix.SpecialLinearGroup.toGL_injective
    apply ALG02GroupTheory.Extensions.StableSteinberg.blockGL_injective h
    rw [← block_toGL T n k h, ← hp, map_one, map_one]
    exact (map_one (blockGL (R := F) h)).symm
  rw [← (T.finite n).extension.range_inl_eq_ker_rightHom] at hker
  obtain ⟨z, rfl⟩ := hker
  rw [T.step_center] at hx
  have hz : z = 1 := (T.finite k).extension.inl_injective (hx.trans (map_one _).symm)
  rw [hz, map_one]

/-- The stable determinant on the existing stable general linear group. -/
def stableDeterminant : StableGL F →* Fˣ :=
  KTheoryFoundations.Specs.StableLinear.lift (fun _ => Matrix.GeneralLinearGroup.det) (by
    intro n k h g
    apply Units.ext
    rw [Matrix.GeneralLinearGroup.val_det_apply, Matrix.GeneralLinearGroup.val_det_apply]
    have hg : (blockGL h g).val = padMatrix g.val h := by
      ext i j
      exact ALG02GroupTheory.Extensions.StableSteinberg.blockGL_apply h g i j
    rw [hg, pad_det])

private def stableMatrixInclusion (n : Stage) : SL F n →* StableGL F :=
  (ofFinite n.val).comp Matrix.SpecialLinearGroup.toGL

private theorem stableMatrix_compatible (n k : Stage) (h : n ≤ k) (g : SL F n) :
    stableMatrixInclusion n g = stableMatrixInclusion k (T.block n k h g) := by
  change ofFinite n.val (Matrix.SpecialLinearGroup.toGL g) =
    ofFinite k.val (Matrix.SpecialLinearGroup.toGL (T.block n k h g))
  rw [block_toGL T n k h, ALG02GroupTheory.Extensions.StableSteinberg.ofFinite_blockGL]

/-- Forget the determinant-one constraint at each stage of the stable base. -/
def stableSLToGL : T.StableSL →* StableGL F where
  toFun := DirectLimit.lift T.block (fun n => stableMatrixInclusion n) (stableMatrix_compatible T)
  map_one' := DirectLimit.lift_one _ _
  map_mul' := DirectLimit.lift_mul _ _

private theorem stableSLToGL_injective : Function.Injective (stableSLToGL T) :=
  DirectLimit.lift_injective T.block _ (stableMatrix_compatible T) fun n =>
    (ALG02GroupTheory.Extensions.StableSteinberg.ofFinite_injective n.val).comp
      Matrix.SpecialLinearGroup.toGL_injective

private theorem stableSLToGL_range : (stableSLToGL T).range = (stableDeterminant (F := F)).ker := by
  ext g
  constructor
  · rintro ⟨x, rfl⟩
    obtain ⟨n, x, rfl⟩ := DirectLimit.exists_eq_mk T.block x
    exact MonoidHom.mem_ker.mpr (Matrix.SpecialLinearGroup.coeToGL_det x)
  · intro hg
    obtain ⟨n, g, rfl⟩ := ALG02GroupTheory.Extensions.StableSteinberg.exists_ofFinite g
    have hd : Matrix.GeneralLinearGroup.det g = 1 := MonoidHom.mem_ker.mp hg
    have hm : g ∈ (Matrix.SpecialLinearGroup.toGL : SL F n →* _).range := by
      rw [Matrix.SpecialLinearGroup.range_toGL_eq_ker_det]
      exact MonoidHom.mem_ker.mpr hd
    obtain ⟨s, hs⟩ := hm
    let k : Stage := ⟨max n 3, le_max_right _ _⟩
    let h : n ≤ k.val := le_max_left _ _
    refine ⟨T.baseAt k (blockSL h s), ?_⟩
    change ofFinite k.val (Matrix.SpecialLinearGroup.toGL (blockSL h s)) = ofFinite n g
    rw [blockSL_toGL, ALG02GroupTheory.Extensions.StableSteinberg.ofFinite_blockGL, hs]

/-- The direct-limit base is canonically the determinant-one subgroup of the stable
general linear group. The equivalence is induced by the usual embedding at each stage. -/
def stableBaseEquiv : T.StableSL ≃* (stableDeterminant (F := F)).ker :=
  (MonoidHom.ofInjective (stableSLToGL_injective T)).trans
    (MulEquiv.subgroupCongr (stableSLToGL_range T))

private def stableCenter : Coeff F →* T.StableCover :=
  (coverInclusion T ⟨3, le_rfl⟩).comp (T.finite ⟨3, le_rfl⟩).extension.inl

private theorem stableCenter_at (n : Stage) (z : Coeff F) :
    stableCenter T z = T.coverAt n ((T.finite n).extension.inl z) := by
  change T.coverAt ⟨3, le_rfl⟩ _ = _
  exact (DirectLimit.eq_of_le (f := T.step) ⟨⟨3, le_rfl⟩, _⟩ n n.prop).trans
    (congrArg (T.coverAt n) (T.step_center ⟨3, le_rfl⟩ n n.prop z))

private def stableExtension : GroupExtension (Coeff F) T.StableCover T.StableSL where
  inl := stableCenter T
  rightHom := stableProjection T
  inl_injective := by
    intro z w e
    obtain ⟨k, hz, hw, eq⟩ := Quotient.eq.mp e
    change T.step ⟨3, le_rfl⟩ k hz ((T.finite ⟨3, le_rfl⟩).extension.inl z) =
      T.step ⟨3, le_rfl⟩ k hw ((T.finite ⟨3, le_rfl⟩).extension.inl w) at eq
    rw [T.step_center, T.step_center] at eq
    exact (T.finite k).extension.inl_injective eq
  rightHom_surjective := by
    intro g
    obtain ⟨n, g, rfl⟩ := DirectLimit.exists_eq_mk T.block g
    obtain ⟨x, hx⟩ := (T.finite n).extension.rightHom_surjective g
    exact ⟨T.coverAt n x, congrArg (T.baseAt n) hx⟩
  range_inl_eq_ker_rightHom := by
    ext x
    constructor
    · rintro ⟨z, rfl⟩
      apply MonoidHom.mem_ker.mpr
      let n : Stage := ⟨3, le_rfl⟩
      change baseInclusion T n ((T.finite n).extension.rightHom ((T.finite n).extension.inl z)) = 1
      rw [GroupExtension.rightHom_inl, map_one]
    · intro h
      obtain ⟨n, x, rfl⟩ := DirectLimit.exists_eq_mk T.step x
      have e : T.baseAt n ((T.finite n).extension.rightHom x) = 1 := MonoidHom.mem_ker.mp h
      obtain ⟨k, hnk, hk⟩ := (DirectLimit.exists_eq_one (f := T.block)
        ⟨n, (T.finite n).extension.rightHom x⟩).mp e
      have he : T.step n k hnk x ∈ (T.finite k).extension.rightHom.ker :=
        MonoidHom.mem_ker.mpr ((T.step_projection n k hnk x).trans hk)
      rw [← (T.finite k).extension.range_inl_eq_ker_rightHom] at he
      obtain ⟨z, hz⟩ := he
      exact ⟨z, (stableCenter_at T k z).trans
        ((congrArg (T.coverAt k) hz).trans (DirectLimit.eq_of_le (f := T.step) ⟨n, x⟩ k hnk).symm)⟩

private theorem hasStableExtension : T.HasStableExtension := by
  refine ⟨stableExtension T, ?_, stableCenter_at T, fun _ _ => rfl⟩
  rintro _ ⟨z, rfl⟩
  apply Subgroup.mem_center_iff.mpr
  intro x
  obtain ⟨n, x, rfl⟩ := DirectLimit.exists_eq_mk T.step x
  change T.coverAt n x * stableCenter T z = stableCenter T z * T.coverAt n x
  rw [stableCenter_at T n]
  let E := (T.finite n).extension
  have hz := Subgroup.mem_center_iff.mp ((T.finite n).central ⟨z, rfl⟩) x
  exact (DirectLimit.mul_def (f := T.step) n x (E.inl z)).trans
    ((congrArg (T.coverAt n) hz).trans (DirectLimit.mul_def (f := T.step) n (E.inl z) x).symm)

end Stable

theorem construction : SpecialLinearExtension.Construction := by
  intro F _
  obtain ⟨M, p, b, compat, hM, actions, padding⟩ := KTheoryFoundations.BruhatActions.construction F
  let roots := fun n => (hM n).2.2.2.2.1
  let central := fun n => (hM n).2.2.1
  exact ⟨M, p, b, compat, hM, actions, tower compat actions roots central padding, padding,
    realizesActions compat actions roots central padding, hasStableExtension _⟩

end KTheoryFoundations.Milnor.SpecialLinearExtension
