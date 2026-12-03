import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Homotopy.FiberGroups

noncomputable section

open scoped unitInterval _root_.Topology Topology.Homotopy

namespace KTheoryFoundations.FiberGroups

open TopologyModelSpec FiberGroupSpec

variable {X Y X' Y' : Type*}
  [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace X'] [TopologicalSpace Y']
  {x : X} {y : Y} {x' : X'} {y' : Y'}

private theorem componentMap_mk (f : C(X, Y)) (p : X) :
    piZeroMap f (ZerothHomotopy.mk p) = ZerothHomotopy.mk (f p) := rfl

private theorem component_eq {p q : X} :
    ZerothHomotopy.mk p = ZerothHomotopy.mk q ↔ Nonempty (Path p q) :=
  Quotient.eq

private theorem pathMap_continuous (P : Type*) [TopologicalSpace P]
    (F : P → I → X) (h : Continuous (Function.uncurry F)) :
    Continuous (fun p ↦ (⟨F p, h.comp (continuous_const.prodMk continuous_id)⟩ : C(I, X))) :=
  ContinuousMap.continuous_of_continuous_uncurry _ h

private def tail (a t : I) : I :=
  ⟨(a : ℝ) + (1 - a) * t, by
    constructor
    · exact add_nonneg a.2.1 (mul_nonneg (sub_nonneg.mpr a.2.2) t.2.1)
    · nlinarith [mul_nonneg (sub_nonneg.mpr a.2.2) (sub_nonneg.mpr t.2.2)]⟩

@[fun_prop] private theorem continuous_tail : Continuous (Function.uncurry tail) := by
  apply Continuous.subtype_mk
  change Continuous (fun p : I × I ↦ (p.1 : ℝ) + (1 - p.1) * p.2)
  fun_prop

@[simp] private theorem tail_zero_left (t : I) : tail 0 t = t := by ext; simp [tail]
@[simp] private theorem tail_zero_right (a : I) : tail a 0 = a := by ext; simp [tail]
@[simp] private theorem tail_one_left (t : I) : tail 1 t = 1 := by ext; simp [tail]
@[simp] private theorem tail_one_right (a : I) : tail a 1 = 1 := by ext; simp [tail]

private def half (t : I) : I := ⟨(t : ℝ) / 2, by constructor <;> linarith [t.2.1, t.2.2]⟩

@[fun_prop] private theorem continuous_half : Continuous half := by
  apply Continuous.subtype_mk
  change Continuous (fun t : I ↦ (t : ℝ) / 2)
  fun_prop

theorem exactProjectionMap (f : BasedMap x y) :
    PointedExact (piZeroMap (projection f).map) (piZeroMap f.map) (ZerothHomotopy.mk y) := by
  intro z
  induction z using ZerothHomotopy.rec with
  | mk z =>
    rw [componentMap_mk, component_eq]
    constructor
    · rintro ⟨p⟩
      exact ⟨ZerothHomotopy.mk ⟨(z, p.toContinuousMap), p.source, p.target⟩, rfl⟩
    · rintro ⟨a, ha⟩
      induction a using ZerothHomotopy.rec with
      | mk q =>
        rw [componentMap_mk, component_eq] at ha
        obtain ⟨α⟩ := ha
        exact ⟨(α.symm.map f.map.continuous).trans (fiberPath q)⟩

private def fiberPathOver (f : BasedMap x y) (q : HomotopyFiber f.map y)
    (α : Path x q.val.1) :
    Path ((loopsToFiber f).map
      (((α.map f.map.continuous).trans (fiberPath q)).cast f.point.symm rfl)) q := by
  let β := (α.map f.map.continuous).trans (fiberPath q)
  let γ : I → C(I, Y) := fun s ↦ ⟨fun t ↦ β (tail (half s) t),
    β.continuous.comp (continuous_tail.comp (continuous_const.prodMk continuous_id))⟩
  have hγ : Continuous γ := pathMap_continuous I (fun s t ↦ β (tail (half s) t)) <|
    β.continuous.comp (continuous_tail.comp ((continuous_half.comp continuous_fst).prodMk
      continuous_snd))
  refine ⟨⟨fun s ↦ ⟨(α s, γ s), ?_, ?_⟩,
    (α.continuous.prodMk hγ).subtype_mk _⟩, ?_, ?_⟩
  · change β (tail (half s) 0) = f.map (α s)
    rw [tail_zero_right]
    have h : ((half s : I) : ℝ) ≤ 1 / 2 := by change (s : ℝ) / 2 ≤ 1 / 2; linarith [s.2.2]
    rw [← Path.extend_apply]
    rw [Path.extend_trans_of_le_half _ _ h]
    have hs : 2 * ((half s : I) : ℝ) = s := by change 2 * ((s : ℝ) / 2) = s; ring
    rw [hs, Path.extend_apply]
    rfl
  · change β (tail (half s) 1) = y
    rw [tail_one_right, β.target]
  · apply Subtype.ext
    apply Prod.ext
    · exact α.source
    · apply ContinuousMap.ext
      intro t
      change β (tail (half 0) t) = β t
      have hz : half 0 = 0 := by ext; simp [half]
      rw [hz, tail_zero_left]
  · apply Subtype.ext
    apply Prod.ext
    · exact α.target
    · apply ContinuousMap.ext
      intro t
      change β (tail (half 1) t) = q.val.2 t
      have h : 1 / 2 ≤ ((tail (half 1) t : I) : ℝ) := by
        change 1 / 2 ≤ (1 : ℝ) / 2 + (1 - 1 / 2) * t
        linarith [t.2.1]
      rw [← Path.extend_apply]
      rw [Path.extend_trans_of_half_le _ _ h]
      have ht : 2 * ((tail (half 1) t : I) : ℝ) - 1 = t := by
        change 2 * ((1 : ℝ) / 2 + (1 - 1 / 2) * t) - 1 = t
        ring
      rw [ht, Path.extend_apply]
      rfl

theorem exactInsertionProjection (f : BasedMap x y) :
    PointedExact (piZeroMap (loopsToFiber f).map) (piZeroMap (projection f).map)
      (ZerothHomotopy.mk x) := by
  intro z
  induction z using ZerothHomotopy.rec with
  | mk q =>
    rw [componentMap_mk, component_eq]
    constructor
    · rintro ⟨α⟩
      refine ⟨ZerothHomotopy.mk
        (((α.symm.map f.map.continuous).trans (fiberPath q)).cast f.point.symm rfl), ?_⟩
      exact ZerothHomotopy.sound (fiberPathOver f q α.symm)
    · rintro ⟨w, hw⟩
      induction w using ZerothHomotopy.rec with
      | mk p =>
        rw [componentMap_mk, component_eq] at hw
        obtain ⟨H⟩ := hw
        exact ⟨H.symm.map (projection f).map.continuous⟩

private def insertionNullPath (f : BasedMap x y) (α : Loops x) :
    Path ((loopsToFiber f).map ((loopMap f).map α)) (fiberBasepoint f) := by
  let γ : I → C(I, Y) := fun s ↦ ⟨fun t ↦ f.map (α (tail s t)),
    f.map.continuous.comp (α.continuous.comp
      (continuous_tail.comp (continuous_const.prodMk continuous_id)))⟩
  have hγ : Continuous γ := pathMap_continuous I (fun s t ↦ f.map (α (tail s t))) <|
    f.map.continuous.comp (α.continuous.comp continuous_tail)
  refine ⟨⟨fun s ↦ ⟨(α s, γ s), ?_, ?_⟩,
    (α.continuous.prodMk hγ).subtype_mk _⟩, ?_, ?_⟩
  · change f.map (α (tail s 0)) = _
    rw [tail_zero_right]
  · change f.map (α (tail s 1)) = _
    rw [tail_one_right, α.target, f.point]
  · apply Subtype.ext
    apply Prod.ext
    · exact α.source
    · apply ContinuousMap.ext
      intro t
      change f.map (α (tail 0 t)) = f.map (α t)
      rw [tail_zero_left]
  · apply Subtype.ext
    apply Prod.ext
    · exact α.target
    · apply ContinuousMap.ext
      intro t
      change f.map (α (tail 1 t)) = y
      rw [tail_one_left, α.target, f.point]

private def mulTime (s t : I) : I :=
  ⟨(s : ℝ) * t, ⟨mul_nonneg s.2.1 t.2.1, (mul_le_mul_of_nonneg_right s.2.2 t.2.1).trans (by simpa using t.2.2)⟩⟩

@[fun_prop] private theorem continuous_mulTime : Continuous (Function.uncurry mulTime) := by
  apply Continuous.subtype_mk
  change Continuous (fun p : I × I ↦ (p.1 : ℝ) * p.2)
  fun_prop

@[simp] private theorem mulTime_zero_left (t : I) : mulTime 0 t = 0 := by ext; simp [mulTime]
@[simp] private theorem mulTime_zero_right (t : I) : mulTime t 0 = 0 := by ext; simp [mulTime]
@[simp] private theorem mulTime_one_left (t : I) : mulTime 1 t = t := by ext; simp [mulTime]

private def liftSquare (f : BasedMap x y) {ℓ : Loops y}
    (H : Path ((loopsToFiber f).map ℓ) (fiberBasepoint f)) :
    Path ((loopMap f).map (H.map (projection f).map.continuous)) ℓ := by
  let F : I × I → Y := fun p ↦ (H p.1).val.2 p.2
  have hF : Continuous F := continuous_eval.comp
    (((continuous_snd.comp continuous_subtype_val).comp
      (H.continuous.comp continuous_fst)).prodMk continuous_snd)
  have h0 (s : I) : F (s, 0) = f.map (H s).val.1 := (H s).property.1
  have h1 (s : I) : F (s, 1) = y := (H s).property.2
  have hv0 (t : I) : F (0, t) = ℓ t := by change (H 0).val.2 t = _; rw [H.source]; rfl
  have hv1 (t : I) : F (1, t) = y := by change (H 1).val.2 t = _; rw [H.target]; rfl
  let diagonal : Loops y :=
    ⟨⟨fun t ↦ F (t, t), hF.comp (continuous_id.prodMk continuous_id)⟩,
      (hv0 0).trans ℓ.source, h1 1⟩
  let L : I → Path y y := fun s ↦ ⟨⟨fun t ↦ F (mulTime s t, t),
    hF.comp ((continuous_mulTime.comp (continuous_const.prodMk continuous_id)).prodMk
      continuous_id)⟩,
    by change F (mulTime s 0, 0) = y; simp [hv0, ℓ.source],
    h1 _⟩
  let R : I → Path y y := fun s ↦ ⟨⟨fun t ↦ F (t, mulTime s t),
    hF.comp (continuous_id.prodMk
      (continuous_mulTime.comp (continuous_const.prodMk continuous_id)))⟩,
    by change F (0, mulTime s 0) = y; simp [hv0, ℓ.source],
    hv1 _⟩
  let p : Path ℓ diagonal := ⟨⟨L, (Path.continuous_uncurry_iff (g := L)).mp <|
    hF.comp (continuous_mulTime.prodMk continuous_snd)⟩,
    by apply Path.ext; funext t; change F (mulTime 0 t, t) = ℓ t; simpa using hv0 t,
    by apply Path.ext; funext t; change F (mulTime 1 t, t) = F (t, t); simp⟩
  let q : Path ((loopMap f).map (H.map (projection f).map.continuous)) diagonal :=
    ⟨⟨R, (Path.continuous_uncurry_iff (g := R)).mp <|
      hF.comp (continuous_snd.prodMk continuous_mulTime)⟩,
      by apply Path.ext; funext t
         change F (t, mulTime 0 t) = f.map (H t).val.1
         simpa using h0 t,
      by apply Path.ext; funext t; change F (t, mulTime 1 t) = F (t, t); simp⟩
  exact q.trans p.symm

theorem exactLoopInsertion (f : BasedMap x y) :
    PointedExact (piZeroMap (loopMap f).map) (piZeroMap (loopsToFiber f).map)
      (ZerothHomotopy.mk (fiberBasepoint f)) := by
  intro z
  induction z using ZerothHomotopy.rec with
  | mk ℓ =>
    rw [componentMap_mk, component_eq]
    constructor
    · rintro ⟨H⟩
      exact ⟨ZerothHomotopy.mk (H.map (projection f).map.continuous),
        ZerothHomotopy.sound (liftSquare f H)⟩
    · rintro ⟨w, hw⟩
      induction w using ZerothHomotopy.rec with
      | mk α =>
        rw [componentMap_mk, component_eq] at hw
        obtain ⟨p⟩ := hw
        exact ⟨(p.symm.map (loopsToFiber f).map.continuous).trans (insertionNullPath f α)⟩

theorem componentExactness : FiberGroupSpec.componentExactness :=
  fun f ↦ ⟨exactLoopInsertion f, exactInsertionProjection f, exactProjectionMap f⟩

theorem boundaryNaturality : FiberGroupSpec.boundaryNaturality := by
  intro X Y X' Y' _ _ _ _ x y x' y' f g a b h n p
  apply GenLoop.ext
  intro t
  apply Subtype.ext
  apply Prod.ext
  · exact a.point
  · exact rfl


section MappingSpaces

variable {P : Type*} [TopologicalSpace P] [LocallyCompactSpace P] {S : Set P}

private abbrev RelMaps {P : Type*} [TopologicalSpace P] (S : Set P) (x : X) :=
  {p : C(P, X) // ∀ u ∈ S, p u = x}

private def relConst (S : Set P) (x : X) : RelMaps S x := ⟨.const P x, fun _ _ ↦ rfl⟩

private def relMap (S : Set P) (f : BasedMap x y) :
    BasedMap (relConst S x) (relConst S y) where
  map := ⟨fun p ↦ ⟨f.map.comp p.val, fun t ht ↦ (congrArg f.map (p.property t ht)).trans f.point⟩,
    ((ContinuousMap.continuous_postcomp f.map).comp continuous_subtype_val).subtype_mk _⟩
  point := by apply Subtype.ext; ext; exact f.point

private def flipFamily {P Q : Type*} [TopologicalSpace P] [TopologicalSpace Q]
    [LocallyCompactSpace P] [LocallyCompactSpace Q]
    (p : C(P, C(Q, X))) : C(Q, C(P, X)) :=
  (p.uncurry.comp ⟨Prod.swap, continuous_swap⟩).curry

private theorem continuous_flipFamily {P Q : Type*} [TopologicalSpace P] [TopologicalSpace Q]
    [LocallyCompactSpace P] [LocallyCompactSpace Q] :
    Continuous (flipFamily : C(P, C(Q, X)) → C(Q, C(P, X))) :=
  ContinuousMap.continuous_curry.comp
    ((ContinuousMap.continuous_precomp _).comp ContinuousMap.continuous_uncurry)

private def relAtPath (q : RelMaps S (loopBasepoint x)) : Path (relConst S x) (relConst S x) :=
  let F := flipFamily ((⟨Path.toContinuousMap, continuous_induced_dom⟩ :
    C(Loops x, C(I, X))).comp q.val)
  ⟨⟨fun s ↦ ⟨F s, fun t ht ↦ congrArg (fun l : Loops x ↦ l s) (q.property t ht)⟩,
    F.continuous.subtype_mk _⟩,
    Subtype.ext (ContinuousMap.ext fun t ↦ (q.val t).source),
    Subtype.ext (ContinuousMap.ext fun t ↦ (q.val t).target)⟩

private def pathAtRel (H : Path (relConst S x) (relConst S x)) :
    RelMaps S (loopBasepoint x) :=
  let F := flipFamily ((⟨Subtype.val, continuous_subtype_val⟩ :
    C(RelMaps S x, C(P, X))).comp H.toContinuousMap)
  ⟨⟨fun t ↦ ⟨F t,
      congrArg (fun q : RelMaps S x ↦ q.val t) H.source,
      congrArg (fun q : RelMaps S x ↦ q.val t) H.target⟩,
    continuous_induced_rng.mpr F.continuous⟩,
    fun t ht ↦ Path.ext (funext fun s ↦ (H s).property t ht)⟩

private def relLoopHomeo (S : Set P) (x : X) :
    RelMaps S (loopBasepoint x) ≃ₜ Loops (relConst S x) where
  toFun := relAtPath
  invFun := pathAtRel
  left_inv q := by apply Subtype.ext; ext; rfl
  right_inv q := by apply Path.ext; funext s; apply Subtype.ext; ext; rfl
  continuous_toFun := by
    apply continuous_induced_rng.mpr
    apply ContinuousMap.continuous_of_continuous_uncurry
    apply Continuous.subtype_mk
    exact ((continuous_flipFamily.comp
      ((ContinuousMap.continuous_postcomp _).comp continuous_subtype_val)).comp
      continuous_fst).eval continuous_snd
  continuous_invFun := by
    apply Continuous.subtype_mk
    apply ContinuousMap.continuous_of_continuous_uncurry
    apply continuous_induced_rng.mpr
    exact ((continuous_flipFamily.comp
      ((ContinuousMap.continuous_postcomp _).comp continuous_induced_dom)).comp
      continuous_fst).eval continuous_snd

private def relAtFiber (f : BasedMap x y) (p : RelMaps S (fiberBasepoint f)) :
    HomotopyFiber (relMap S f).map (relConst S y) := by
  let F := flipFamily ((⟨fun q ↦ q.val.2, continuous_snd.comp continuous_subtype_val⟩ :
    C(HomotopyFiber f.map y, C(I, Y))).comp p.val)
  let a := (relMap S (projection f)).map p
  have hF (s : I) (t : P) (ht : t ∈ S) : F s t = y :=
    congrArg (fun q : HomotopyFiber f.map y ↦ q.val.2 s) (p.property t ht)
  refine ⟨(a, ⟨fun s ↦ ⟨F s, hF s⟩, F.continuous.subtype_mk hF⟩), ?_, ?_⟩
  · exact Subtype.ext (ContinuousMap.ext fun t ↦ (p.val t).property.1)
  · exact Subtype.ext (ContinuousMap.ext fun t ↦ (p.val t).property.2)

private def fiberAtRel (f : BasedMap x y)
    (p : HomotopyFiber (relMap S f).map (relConst S y)) :
    RelMaps S (fiberBasepoint f) := by
  let F := flipFamily ((⟨Subtype.val, continuous_subtype_val⟩ :
    C(RelMaps S y, C(P, Y))).comp p.val.2)
  refine ⟨⟨fun t ↦ ⟨(p.val.1.val t, F t), ?_, ?_⟩,
    (p.val.1.val.continuous.prodMk F.continuous).subtype_mk _⟩, ?_⟩
  · exact congrArg (fun q : RelMaps S y ↦ q.val t) p.property.1
  · exact congrArg (fun q : RelMaps S y ↦ q.val t) p.property.2
  · intro t ht
    apply Subtype.ext
    apply Prod.ext
    · exact p.val.1.property t ht
    · exact ContinuousMap.ext fun s ↦ (p.val.2 s).property t ht

private def relFiberHomeo (S : Set P) (f : BasedMap x y) :
    RelMaps S (fiberBasepoint f) ≃ₜ HomotopyFiber (relMap S f).map (relConst S y) where
  toFun := relAtFiber f
  invFun := fiberAtRel f
  left_inv p := by
    apply Subtype.ext
    ext t
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · ext; rfl
  right_inv p := by
    apply Subtype.ext
    apply Prod.ext
    · apply Subtype.ext; ext; rfl
    · apply ContinuousMap.ext
      intro s
      apply Subtype.ext
      ext
      rfl
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply Continuous.prodMk
    · exact (relMap S (projection f)).map.continuous
    · apply ContinuousMap.continuous_of_continuous_uncurry
      apply Continuous.subtype_mk
      exact ((continuous_flipFamily.comp
        ((ContinuousMap.continuous_postcomp _).comp continuous_subtype_val)).comp
        continuous_fst).eval continuous_snd
  continuous_invFun := by
    apply Continuous.subtype_mk
    apply ContinuousMap.continuous_of_continuous_uncurry
    apply Continuous.subtype_mk
    apply Continuous.prodMk
    · exact ((continuous_subtype_val.comp
        (continuous_fst.comp continuous_subtype_val)).comp continuous_fst).eval continuous_snd
    · exact ((continuous_flipFamily.comp ((ContinuousMap.continuous_postcomp _).comp
        (continuous_snd.comp continuous_subtype_val))).comp continuous_fst).eval continuous_snd

end MappingSpaces

private theorem exactOfEquiv {A B C A' B' C' : Type*}
    {a : A → B} {b : B → C} {c : C} {a' : A' → B'} {b' : B' → C'} {c' : C'}
    (eA : A ≃ A') (eB : B ≃ B') (eC : C ≃ C')
    (ha : ∀ p, eB (a p) = a' (eA p)) (hb : ∀ q, eC (b q) = b' (eB q))
    (hc : eC c = c') (h : PointedExact a' b' c') : PointedExact a b c := by
  intro q
  rw [← eC.injective.eq_iff, hb, hc, h]
  constructor
  · rintro ⟨p, hp⟩
    refine ⟨eA.symm p, eB.injective ?_⟩
    rw [ha, eA.apply_symm_apply, hp]
  · rintro ⟨p, hp⟩
    exact ⟨eA p, (ha p).symm.trans (congrArg eB hp)⟩

private def componentEquiv (e : X ≃ₜ Y) : PiZero X ≃ PiZero Y :=
  Quotient.congr e.toEquiv fun p q ↦
    ⟨fun ⟨H⟩ ↦ ⟨H.map e.continuous⟩, fun ⟨H⟩ ↦
      ⟨(H.map e.symm.continuous).cast (e.symm_apply_apply p).symm
        (e.symm_apply_apply q).symm⟩⟩

private theorem componentExactOfHomeo
    {A B C A' B' C' : Type*} [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace C]
    [TopologicalSpace A'] [TopologicalSpace B'] [TopologicalSpace C']
    {a : C(A, B)} {b : C(B, C)} {c : C} {a' : C(A', B')} {b' : C(B', C')} {c' : C'}
    (eA : A ≃ₜ A') (eB : B ≃ₜ B') (eC : C ≃ₜ C')
    (ha : ∀ p, eB (a p) = a' (eA p)) (hb : ∀ q, eC (b q) = b' (eB q))
    (hc : eC c = c')
    (h : PointedExact (piZeroMap a') (piZeroMap b') (ZerothHomotopy.mk c')) :
    PointedExact (piZeroMap a) (piZeroMap b) (ZerothHomotopy.mk c) := by
  apply exactOfEquiv (componentEquiv eA) (componentEquiv eB) (componentEquiv eC) _ _ _ h
  · intro p
    induction p using ZerothHomotopy.rec with
    | mk p => exact congrArg ZerothHomotopy.mk (ha p)
  · intro q
    induction q using ZerothHomotopy.rec with
    | mk q => exact congrArg ZerothHomotopy.mk (hb q)
  · exact congrArg ZerothHomotopy.mk hc

theorem cubicalExactness : FiberGroupSpec.cubicalExactness := by
  intro X Y _ _ x y f n
  let S := Cube.boundary (Fin n)
  let F := relMap S f
  let e := relFiberHomeo S f
  let eX := relLoopHomeo S x
  let eY := relLoopHomeo S y
  refine ⟨?_, ?_, ?_⟩
  · apply componentExactOfHomeo eX eY e _ _ _ (exactLoopInsertion F)
    · intro p
      apply Path.ext
      funext s
      apply Subtype.ext
      rfl
    · intro p
      apply Subtype.ext
      apply Prod.ext
      · rfl
      · apply ContinuousMap.ext
        intro s
        apply Subtype.ext
        rfl
    · apply Subtype.ext
      apply Prod.ext
      · rfl
      · apply ContinuousMap.ext
        intro s
        apply Subtype.ext
        rfl
  · apply componentExactOfHomeo eY e (Homeomorph.refl _) _ _ rfl (exactInsertionProjection F)
    · intro p
      apply Subtype.ext
      apply Prod.ext
      · rfl
      · apply ContinuousMap.ext
        intro s
        apply Subtype.ext
        rfl
    · intro p
      rfl
  · apply componentExactOfHomeo e (Homeomorph.refl _) (Homeomorph.refl _)
      _ _ rfl (exactProjectionMap F)
    · intro p
      rfl
    · intro p
      rfl

private def pathRelHomeo (x : X) : Loops x ≃ₜ RelMaps ({0, 1} : Set I) x where
  toFun p := ⟨p.toContinuousMap, fun t ht ↦ by
    rcases ht with rfl | ht
    · exact p.source
    · have ht' : t = 1 := ht
      subst t
      exact p.target⟩
  invFun p := ⟨p.val, p.property _ (Or.inl rfl), p.property _ (Or.inr rfl)⟩
  left_inv p := Path.ext rfl
  right_inv p := Subtype.ext rfl
  continuous_toFun := continuous_induced_dom.subtype_mk _
  continuous_invFun := continuous_induced_rng.mpr continuous_subtype_val

private def fiberHomeoOfSquare {f : BasedMap x y} {g : BasedMap x' y'}
    (a : X ≃ₜ X') (b : Y ≃ₜ Y') (ha : a x = x') (hb : b y = y')
    (h : ∀ p, b (f.map p) = g.map (a p)) :
    HomotopyFiber f.map y ≃ₜ HomotopyFiber g.map y' := by
  let A : BasedMap x x' := ⟨⟨a, a.continuous⟩, ha⟩
  let B : BasedMap y y' := ⟨⟨b, b.continuous⟩, hb⟩
  let A' : BasedMap x' x := ⟨⟨a.symm, a.symm.continuous⟩, a.symm_apply_eq.mpr ha.symm⟩
  let B' : BasedMap y' y := ⟨⟨b.symm, b.symm.continuous⟩, b.symm_apply_eq.mpr hb.symm⟩
  have H : B.map.comp f.map = g.map.comp A.map := ContinuousMap.ext h
  have H' : B'.map.comp g.map = f.map.comp A'.map := by
    apply ContinuousMap.ext
    intro p
    change b.symm (g.map p) = f.map (a.symm p)
    apply b.injective
    rw [b.apply_symm_apply, h, a.apply_symm_apply]
  let forward := (squareFiberMap A B H).map
  let backward := (squareFiberMap A' B' H').map
  refine ⟨⟨forward, backward, ?_, ?_⟩, forward.continuous, backward.continuous⟩
  · intro p
    apply Subtype.ext
    apply Prod.ext
    · exact a.symm_apply_apply _
    · exact ContinuousMap.ext fun t ↦ b.symm_apply_apply (p.val.2 t)
  · intro p
    apply Subtype.ext
    apply Prod.ext
    · exact a.apply_symm_apply _
    · exact ContinuousMap.ext fun t ↦ b.apply_symm_apply (p.val.2 t)

/-- Looping sends the based path fiber to the path fiber of the loop map. -/
def loopFiberHomeo (f : BasedMap x y) :
    Loops (fiberBasepoint f) ≃ₜ HomotopyFiber (loopMap f).map (loopBasepoint y) := by
  let S : Set I := {0, 1}
  refine (pathRelHomeo (fiberBasepoint f)).trans ((relFiberHomeo S f).trans
    (fiberHomeoOfSquare (pathRelHomeo x).symm (pathRelHomeo y).symm rfl rfl ?_))
  intro p
  apply Path.ext
  rfl

theorem loopFiberComparison : FiberGroupSpec.loopFiberComparison := by
  intro X Y _ _ x y f
  refine ⟨loopFiberHomeo f, ?_, fun p t ↦ rfl, fun p s t ↦ rfl⟩
  apply Subtype.ext
  apply Prod.ext
  · apply Path.ext
    rfl
  · apply ContinuousMap.ext
    intro s
    apply Path.ext
    rfl


section HomotopyGroups

private theorem cubeHomotopicIff (n : ℕ) (p q : Cubes n x) :
    GenLoop.Homotopic p q ↔ Nonempty (Path p q) := by
  constructor
  · rintro ⟨H⟩
    let F := H.toContinuousMap.curry
    have hF (t : I) (u : Fin n → I) (hu : u ∈ Cube.boundary (Fin n)) : F t u = x :=
      (H.eq_fst t hu).trans (p.property u hu)
    refine ⟨⟨⟨fun t ↦ ⟨F t, hF t⟩, F.continuous.subtype_mk hF⟩, ?_, ?_⟩⟩
    · exact Subtype.ext (ContinuousMap.ext H.apply_zero)
    · exact Subtype.ext (ContinuousMap.ext H.apply_one)
  · rintro ⟨H⟩
    refine ⟨⟨⟨⟨fun t ↦ H t.1 t.2, ?_⟩, ?_, ?_⟩, ?_⟩⟩
    · exact (H.continuous.comp continuous_fst).eval continuous_snd
    · intro u
      exact congrArg (fun a : Cubes n x ↦ a u) H.source
    · intro u
      exact congrArg (fun a : Cubes n x ↦ a u) H.target
    · intro t u hu
      exact ((H t).property u hu).trans (p.property u hu).symm

/-- The representative-preserving equivalence between the two quotients. -/
def cubeClassEquiv (x : X) (n : ℕ) : HomotopyGroup.Pi n X x ≃ PiZero (Cubes n x) :=
  Quotient.congr (Equiv.refl _) (cubeHomotopicIff n)

theorem cubeClasses : FiberGroupSpec.cubeClasses :=
  fun x n ↦ ⟨cubeClassEquiv x n, fun _ ↦ rfl⟩

@[simp] private theorem cubeShift_apply (n : ℕ) (p : Cubes (n + 1) x)
    (u : Fin n → I) (s : I) : cubeShift n p u s = p (Fin.cons s u) := rfl

private def cubeUnshift (n : ℕ) (p : Cubes n (loopBasepoint x)) : Cubes (n + 1) x := by
  let F : C((Fin n → I) × I, X) :=
    (((⟨Path.toContinuousMap, continuous_induced_dom⟩ : C(Loops x, C(I, X)))).comp
      p.val).uncurry
  let T : C((Fin (n + 1) → I), (Fin n → I) × I) :=
    ⟨fun u ↦ (Fin.tail u, u 0),
      (continuous_pi fun i ↦ continuous_apply i.succ).prodMk (continuous_apply 0)⟩
  refine ⟨F.comp T, ?_⟩
  rintro u ⟨j, hj⟩
  change p (Fin.tail u) (u 0) = x
  rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨i, rfl⟩
  · rcases hj with hj | hj
    · rw [hj, (p (Fin.tail u)).source]
    · rw [hj, (p (Fin.tail u)).target]
  · have he : p (Fin.tail u) = loopBasepoint x := p.property _ ⟨i, hj⟩
    rw [he]
    rfl

private def cubeShiftHomeo (n : ℕ) (x : X) : Cubes (n + 1) x ≃ₜ Cubes n (loopBasepoint x) where
  toFun := cubeShift n
  invFun := cubeUnshift n
  left_inv p := by
    apply GenLoop.ext
    intro u
    change p (Fin.cons (u 0) (Fin.tail u)) = p u
    rw [Fin.cons_self_tail]
  right_inv p := by
    apply GenLoop.ext
    intro u
    apply Path.ext
    funext s
    change p (Fin.tail (Fin.cons (α := fun _ ↦ I) s u)) (Fin.cons (α := fun _ ↦ I) s u 0) = p u s
    simp
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply ContinuousMap.continuous_of_continuous_uncurry
    apply continuous_induced_rng.mpr
    exact ((ContinuousMap.continuous_curry.comp
      ((ContinuousMap.continuous_precomp _).comp continuous_subtype_val)).comp
      continuous_fst).eval continuous_snd
  continuous_invFun := by
    apply Continuous.subtype_mk
    exact (ContinuousMap.continuous_precomp _).comp (ContinuousMap.continuous_uncurry.comp
      ((ContinuousMap.continuous_postcomp _).comp continuous_subtype_val))

private def shiftEquiv (x : X) (n : ℕ) :
    HomotopyGroup.Pi (n + 1) X x ≃ HomotopyGroup.Pi n (Loops x) (loopBasepoint x) :=
  (cubeClassEquiv x (n + 1)).trans <|
    (componentEquiv (cubeShiftHomeo n x)).trans (cubeClassEquiv (loopBasepoint x) n).symm

@[simp] private theorem shiftEquiv_mk (n : ℕ) (p : Cubes (n + 1) x) :
    shiftEquiv x n (Quotient.mk _ p) = Quotient.mk _ (cubeShift n p) := rfl

private theorem cubeShift_transAt (n : ℕ) (i : Fin n) (p q : Cubes (n + 1) x) :
    cubeShift n (GenLoop.transAt i.succ p q) =
      GenLoop.transAt i (cubeShift n p) (cubeShift n q) := by
  apply GenLoop.ext
  intro u
  apply Path.ext
  funext s
  change cubeShift n (GenLoop.transAt i.succ p q) u s =
    GenLoop.transAt i (cubeShift n p) (cubeShift n q) u s
  simp only [cubeShift_apply, GenLoop.transAt, GenLoop.coe_copy, Fin.cons_succ]
  split_ifs <;> simp only [cubeShift_apply, Fin.cons_update]

private def cubeMk {n : ℕ} (p : Cubes n x) : HomotopyGroup.Pi n X x := Quotient.mk _ p

private theorem cubeMk_mul {n : ℕ} (i : Fin (n + 1)) (p q : Cubes (n + 1) x) :
    cubeMk p * cubeMk q = cubeMk (GenLoop.transAt i q p) :=
  HomotopyGroup.mul_spec (i := i)

/-- The dimension shift in positive degrees, preserving the actual group laws. -/
def shiftMulEquiv (x : X) (n : ℕ) : PiSucc (n + 1) x ≃* PiSucc n (loopBasepoint x) where
  toEquiv := shiftEquiv x (n + 1)
  map_mul' a b := Quotient.inductionOn₂ a b fun p q ↦ by
    change shiftEquiv x (n + 1) (cubeMk p * cubeMk q) =
      shiftEquiv x (n + 1) (cubeMk p) * shiftEquiv x (n + 1) (cubeMk q)
    rw [cubeMk_mul (0 : Fin (n + 1)).succ]
    change cubeMk (cubeShift (n + 1) (GenLoop.transAt (0 : Fin (n + 1)).succ q p)) =
      cubeMk (cubeShift (n + 1) p) * cubeMk (cubeShift (n + 1) q)
    rw [cubeShift_transAt, cubeMk_mul (0 : Fin (n + 1))]

theorem positiveShift : FiberGroupSpec.positiveShift :=
  fun x n ↦ ⟨shiftMulEquiv x n, fun _ ↦ rfl⟩

/-- The fundamental group identified with the components of the based loop space. -/
def loopComponentEquiv (x : X) : PiSucc 0 x ≃ PiZero (Loops x) :=
  (shiftEquiv x 0).trans (HomotopyGroup.pi0EquivZerothHomotopy (X := Loops x)
    (x := loopBasepoint x))

theorem loopComponentEquiv_mk (p : Cubes 1 x) :
    loopComponentEquiv x (cubeMk p) =
      ZerothHomotopy.mk (genLoopEquivOfUnique (Fin 1) p) := by
  apply congrArg ZerothHomotopy.mk
  apply Path.ext
  funext t
  apply congrArg p
  funext i
  have hi : i = 0 := Fin.eq_zero i
  subst i
  change Fin.cons (α := fun _ ↦ I) t (0 : Fin 0 → I) 0 = t
  exact Fin.cons_zero _ _

theorem loopComponentEquiv_mul (p q : Loops x) :
    loopComponentEquiv x ((loopComponentEquiv x).symm (ZerothHomotopy.mk p) *
      (loopComponentEquiv x).symm (ZerothHomotopy.mk q)) = ZerothHomotopy.mk (q.trans p) := by
  obtain ⟨p, rfl⟩ := (genLoopEquivOfUnique (X := X) (x := x) (Fin 1)).surjective p
  obtain ⟨q, rfl⟩ := (genLoopEquivOfUnique (X := X) (x := x) (Fin 1)).surjective q
  rw [← loopComponentEquiv_mk p, ← loopComponentEquiv_mk q,
    Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  change loopComponentEquiv x (cubeMk p * cubeMk q) = _
  rw [cubeMk_mul (default : Fin 1)]
  rw [loopComponentEquiv_mk, HomotopyGroup.genLoopEquivOfUnique_transAt]

theorem componentShift : FiberGroupSpec.componentShift :=
  fun x ↦ ⟨loopComponentEquiv x, loopComponentEquiv_mk, loopComponentEquiv_mul⟩

end HomotopyGroups


section ExactSequence

private theorem cubeClassEquiv_natural (n : ℕ) (f : BasedMap x y) (u : PiSucc n x) :
    cubeClassEquiv y (n + 1) (piSuccMap n f u) =
      piZeroMap (cubesMap (n + 1) f).map (cubeClassEquiv x (n + 1) u) :=
  Quotient.inductionOn' u fun _ ↦ rfl

theorem shiftMulEquiv_natural (f : BasedMap x y) (n : ℕ) (u : PiSucc (n + 1) x) :
    shiftMulEquiv y n (piSuccMap (n + 1) f u) =
      piSuccMap n (loopMap f) (shiftMulEquiv x n u) := by
  induction u using Quotient.inductionOn' with
  | _ p =>
    apply congrArg (cubeMk (x := loopBasepoint y))
    apply GenLoop.ext
    intro t
    apply Path.ext
    rfl

theorem loopedGroupExactness : FiberGroupSpec.loopedGroupExactness := by
  intro X Y _ _ x y f n
  obtain ⟨h₁, h₂, h₃⟩ := cubicalExactness f (n + 1)
  let eX := cubeClassEquiv x (n + 1)
  let eY := cubeClassEquiv y (n + 1)
  let eF := cubeClassEquiv (fiberBasepoint f) (n + 1)
  let eLX := cubeClassEquiv (loopBasepoint x) (n + 1)
  let eLY := cubeClassEquiv (loopBasepoint y) (n + 1)
  exact ⟨exactOfEquiv eLX eLY eF
      (cubeClassEquiv_natural n (loopMap f)) (cubeClassEquiv_natural n (loopsToFiber f)) rfl h₁,
    exactOfEquiv eLY eF eX
      (cubeClassEquiv_natural n (loopsToFiber f)) (cubeClassEquiv_natural n (projection f)) rfl h₂,
    exactOfEquiv eF eX eY
      (cubeClassEquiv_natural n (projection f)) (cubeClassEquiv_natural n f) rfl h₃⟩

/-- The connecting homomorphism, obtained by inserting a loop above the source
basepoint after dimension shifting. -/
def boundaryMap (f : BasedMap x y) (n : ℕ) :
    PiSucc (n + 1) y →* PiSucc n (fiberBasepoint f) :=
  (piSuccMap n (loopsToFiber f)).comp (shiftMulEquiv y n).toMonoidHom

theorem boundaryMap_natural {f : BasedMap x y} {g : BasedMap x' y'}
    (a : BasedMap x x') (b : BasedMap y y') (h : b.map.comp f.map = g.map.comp a.map) (n : ℕ) :
    (piSuccMap n (squareFiberMap a b h)).comp (boundaryMap f n) =
      (boundaryMap g n).comp (piSuccMap (n + 1) b) := by
  apply MonoidHom.ext
  intro u
  induction u using Quotient.inductionOn' with
  | _ p => exact congrArg cubeMk (boundaryNaturality a b h (n + 1) p)

theorem exactHomotopyGroups (f : BasedMap x y) (n : ℕ) :
    PointedExact (piSuccMap (n + 1) f) (boundaryMap f n) 1 ∧
    PointedExact (boundaryMap f n) (piSuccMap n (projection f)) 1 ∧
    PointedExact (piSuccMap n (projection f)) (piSuccMap n f) 1 := by
  obtain ⟨h₁, h₂, h₃⟩ := loopedGroupExactness f n
  refine ⟨?_, ?_, h₃⟩
  · exact exactOfEquiv (shiftMulEquiv x n).toEquiv (shiftMulEquiv y n).toEquiv
      (Equiv.refl _) (shiftMulEquiv_natural f n) (fun _ ↦ rfl) rfl h₁
  · exact exactOfEquiv (shiftMulEquiv y n).toEquiv (Equiv.refl _) (Equiv.refl _)
      (fun _ ↦ rfl) (fun _ ↦ rfl) rfl h₂

theorem groupExactness : FiberGroupSpec.groupExactness :=
  fun f n ↦ ⟨boundaryMap f n, fun _ ↦ rfl, exactHomotopyGroups f n⟩

/-- The dimension-zero boundary sends the component of a loop to the
component of its insertion in the path fiber. -/
def componentBoundary (f : BasedMap x y) :
    PiSucc 0 y → PiZero (HomotopyFiber f.map y) :=
  piZeroMap (loopsToFiber f).map ∘ loopComponentEquiv y

theorem loopComponentEquiv_natural (f : BasedMap x y) (u : PiSucc 0 x) :
    loopComponentEquiv y (piSuccMap 0 f u) =
      piZeroMap (loopMap f).map (loopComponentEquiv x u) := by
  induction u using Quotient.inductionOn' with
  | _ p =>
    change loopComponentEquiv y (cubeMk ((cubesMap 1 f).map p)) =
      piZeroMap (loopMap f).map (loopComponentEquiv x (cubeMk p))
    rw [loopComponentEquiv_mk, loopComponentEquiv_mk, componentMap_mk]
    rfl

theorem exactPiOneBoundary (f : BasedMap x y) :
    PointedExact (piSuccMap 0 f) (componentBoundary f)
      (ZerothHomotopy.mk (fiberBasepoint f)) :=
  exactOfEquiv (loopComponentEquiv x) (loopComponentEquiv y) (Equiv.refl _)
    (loopComponentEquiv_natural f) (fun _ ↦ rfl) rfl (exactLoopInsertion f)

theorem exactBoundaryComponents (f : BasedMap x y) :
    PointedExact (componentBoundary f) (piZeroMap (projection f).map)
      (ZerothHomotopy.mk x) :=
  exactOfEquiv (loopComponentEquiv y) (Equiv.refl _) (Equiv.refl _)
    (fun _ ↦ rfl) (fun _ ↦ rfl) rfl (exactInsertionProjection f)

theorem terminalExactness : FiberGroupSpec.terminalExactness :=
  fun f ↦ ⟨loopComponentEquiv _, loopComponentEquiv_mk, exactPiOneBoundary f,
    exactBoundaryComponents f, exactProjectionMap f⟩

theorem shiftNaturality : FiberGroupSpec.shiftNaturality where
  left f := ⟨loopComponentEquiv _, loopComponentEquiv _, loopComponentEquiv_mk,
    loopComponentEquiv_mk, loopComponentEquiv_natural f⟩
  right f n := ⟨shiftMulEquiv _ n, shiftMulEquiv _ n, fun _ ↦ rfl, fun _ ↦ rfl,
    shiftMulEquiv_natural f n⟩

end ExactSequence


/-- The group of components of the based loop space, with the common
multiplication convention for homotopy groups. -/
@[instance_reducible] def loopComponentGroup (x : X) : Group (PiZero (Loops x)) :=
  (loopComponentEquiv x).symm.group

theorem loopComponent_mul {x : X} (p q : Loops x) :
    letI := loopComponentGroup x
    ZerothHomotopy.mk p * ZerothHomotopy.mk q = ZerothHomotopy.mk (q.trans p) :=
  loopComponentEquiv_mul p q

/-- The induced homomorphism on the components of the loop space. -/
def loopComponentHom (f : BasedMap x y) :
    letI := loopComponentGroup x
    letI := loopComponentGroup y
    PiZero (Loops x) →* PiZero (Loops y) := by
  letI := loopComponentGroup x
  letI := loopComponentGroup y
  let eX := loopComponentEquiv x
  let eY := loopComponentEquiv y
  let k := piSuccMap 0 f
  refine { toFun := fun u ↦ eY (k (eX.symm u)), map_one' := ?_, map_mul' := ?_ }
  · change eY (k (eX.symm (eX 1))) = eY 1
    rw [eX.symm_apply_apply, map_one]
  · intro p q
    change eY (k (eX.symm (eX (eX.symm p * eX.symm q)))) =
      eY (eY.symm (eY (k (eX.symm p))) * eY.symm (eY (k (eX.symm q))))
    simp only [Equiv.symm_apply_apply, map_mul]

theorem loopComponentHom_apply (f : BasedMap x y) (u : PiZero (Loops x)) :
    loopComponentHom f u = piZeroMap (loopMap f).map u := by
  change loopComponentEquiv y (piSuccMap 0 f ((loopComponentEquiv x).symm u)) = _
  rw [loopComponentEquiv_natural, Equiv.apply_symm_apply]

private theorem loopComponentHom_transport (f : BasedMap x y) (u : PiZero (Loops x)) :
    (loopComponentEquiv y).symm (loopComponentHom f u) =
      piSuccMap 0 f ((loopComponentEquiv x).symm u) :=
  (loopComponentEquiv y).symm_apply_apply _

/-- In degree zero the exactness after looping holds for the actual component
groups and the homomorphisms induced by the looped maps. -/
theorem exactLoopComponents (f : BasedMap x y) :
    letI := loopComponentGroup (loopBasepoint x)
    letI := loopComponentGroup (loopBasepoint y)
    letI := loopComponentGroup (fiberBasepoint f)
    letI := loopComponentGroup x
    letI := loopComponentGroup y
    PointedExact (loopComponentHom (loopMap f)) (loopComponentHom (loopsToFiber f)) 1 ∧
    PointedExact (loopComponentHom (loopsToFiber f)) (loopComponentHom (projection f)) 1 ∧
    PointedExact (loopComponentHom (projection f)) (loopComponentHom f) 1 := by
  obtain ⟨h₁, h₂, h₃⟩ := loopedGroupExactness f 0
  exact ⟨exactOfEquiv (loopComponentEquiv _).symm (loopComponentEquiv _).symm
      (loopComponentEquiv _).symm (loopComponentHom_transport (loopMap f))
      (loopComponentHom_transport (loopsToFiber f)) ((loopComponentEquiv _).symm_apply_apply 1) h₁,
    exactOfEquiv (loopComponentEquiv _).symm (loopComponentEquiv _).symm
      (loopComponentEquiv _).symm (loopComponentHom_transport (loopsToFiber f))
      (loopComponentHom_transport (projection f)) ((loopComponentEquiv _).symm_apply_apply 1) h₂,
    exactOfEquiv (loopComponentEquiv _).symm (loopComponentEquiv _).symm
      (loopComponentEquiv _).symm (loopComponentHom_transport (projection f))
      (loopComponentHom_transport f) ((loopComponentEquiv _).symm_apply_apply 1) h₃⟩

theorem loopFiberHomeo_projection (f : BasedMap x y) (p : Loops (fiberBasepoint f)) :
    (projection (loopMap f)).map (loopFiberHomeo f p) =
      (loopMap (projection f)).map p := by
  apply Path.ext
  rfl

theorem projection_natural {f : BasedMap x y} {g : BasedMap x' y'}
    (a : BasedMap x x') (b : BasedMap y y') (h : b.map.comp f.map = g.map.comp a.map) :
    (projection g).map.comp (squareFiberMap a b h).map = a.map.comp (projection f).map :=
  rfl

theorem insertion_natural {f : BasedMap x y} {g : BasedMap x' y'}
    (a : BasedMap x x') (b : BasedMap y y') (h : b.map.comp f.map = g.map.comp a.map) :
    (squareFiberMap a b h).map.comp (loopsToFiber f).map =
      (loopsToFiber g).map.comp (loopMap b).map := by
  apply ContinuousMap.ext
  intro p
  exact Subtype.ext (Prod.ext a.point rfl)

theorem componentBoundary_natural {f : BasedMap x y} {g : BasedMap x' y'}
    (a : BasedMap x x') (b : BasedMap y y') (h : b.map.comp f.map = g.map.comp a.map)
    (u : PiSucc 0 y) :
    piZeroMap (squareFiberMap a b h).map (componentBoundary f u) =
      componentBoundary g (piSuccMap 0 b u) := by
  unfold componentBoundary
  simp only [Function.comp_apply, loopComponentEquiv_natural]
  generalize loopComponentEquiv y u = q
  induction q using ZerothHomotopy.rec with
  | mk p => exact congrArg ZerothHomotopy.mk (DFunLike.congr_fun (insertion_natural a b h) p)

end KTheoryFoundations.FiberGroups
