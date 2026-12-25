import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO03_D02_01
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO03_C02_01
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO03_C02_05
import Mathlib.Tactic.LinearCombination
import Batteries.Tactic.OpenPrivate

namespace JointGeometry.Projective

open private normalized_frame_basis from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO03_C02_04

variable {F M : Type*} [Field F] [AddCommGroup M] [Module F M]

private abbrev Coord (F : Type*) := Fin 3 → F

private abbrev join (x y : Projectivization F M) := x.submodule ⊔ y.submodule

private theorem mem_join_coords (e : M ≃ₗ[F] Coord F)
    {x y : Coord F} {hx : e.symm x ≠ 0} {hy : e.symm y ≠ 0} {z : M} :
    z ∈ join (Projectivization.mk F (e.symm x) hx) (Projectivization.mk F (e.symm y) hy) ↔
      ∃ a b : F, a • x + b • y = e z := by
  simp only [join, Projectivization.submodule_mk, ← Submodule.span_insert,
    Submodule.mem_span_pair]
  constructor <;> rintro ⟨a, b, h⟩ <;> refine ⟨a, b, ?_⟩
  · simpa using congrArg e h
  · simpa using congrArg e.symm h

private theorem meet_coords (e : M ≃ₗ[F] Coord F)
    {x y r s w : Coord F}
    {hx : e.symm x ≠ 0} {hy : e.symm y ≠ 0} {hr : e.symm r ≠ 0} {hs : e.symm s ≠ 0}
    {hw : e.symm w ≠ 0}
    (h : ∀ z : Coord F,
      ((∃ a b : F, a • x + b • y = z) ∧ (∃ c d : F, c • r + d • s = z)) ↔
        ∃ t : F, t • w = z) :
    (Projectivization.mk F (e.symm w) hw).submodule =
      join (Projectivization.mk F (e.symm x) hx) (Projectivization.mk F (e.symm y) hy) ⊓
      join (Projectivization.mk F (e.symm r) hr) (Projectivization.mk F (e.symm s) hs) := by
  ext z
  rw [Submodule.mem_inf, mem_join_coords, mem_join_coords, h, Projectivization.submodule_mk,
    Submodule.mem_span_singleton]
  constructor <;> rintro ⟨t, ht⟩ <;> refine ⟨t, ?_⟩
  · simpa using congrArg e ht
  · simpa using congrArg e.symm ht

private theorem collinear_iff_mem_join [FiniteDimensional F M] {E U V : Projectivization F M} (hne : U ≠ V) :
    (∃ L : Submodule F M, IsLine L ∧ E ∈ pointSet L ∧ U ∈ pointSet L ∧ V ∈ pointSet L) ↔
      E.submodule ≤ join U V := by
  obtain ⟨hL, L, huniq, hu⟩ := line_through_points U V hne
  have hU' : U ∈ pointSet (join U V) := show U.submodule ≤ join U V from le_sup_left
  have hV' : V ∈ pointSet (join U V) := show V.submodule ≤ join U V from le_sup_right
  constructor
  · rintro ⟨S, hS, hE, hU, hV⟩
    have heq := (hu S ⟨hS, hU, hV⟩).trans
      (hu (join U V) ⟨hL, hU', hV'⟩).symm
    exact heq ▸ hE
  · exact fun hE => ⟨join U V, hL, hE, hU', hV'⟩

-- The following coefficient identities compute the four intersections.
private theorem diagonalE (z : Coord F) :
    ((∃ a b : F, a • ![1, 0, 0] + b • ![0, 1, 0] = z) ∧
      (∃ c d : F, c • ![0, 0, 1] + d • ![1, 1, 1] = z)) ↔
    ∃ t : F, t • ![1, 1, 0] = z := by
  constructor
  · rintro ⟨⟨a, b, hl⟩, ⟨c, d, hr⟩⟩
    have hl2 := congrFun hl (2 : Fin 3)
    have hr0 := congrFun hr (0 : Fin 3)
    have hr1 := congrFun hr (1 : Fin 3)
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail, Function.comp_apply,
      Fin.succ_zero_eq_one, mul_one, mul_zero, zero_add, add_zero] at *
    refine ⟨d, ?_⟩
    ext i
    fin_cases i <;> simp
    · linear_combination hr0
    · linear_combination hr1
    · linear_combination hl2
  · rintro ⟨t, rfl⟩
    constructor
    · refine ⟨t, t, ?_⟩
      ext i
      fin_cases i <;> simp
    · refine ⟨-t, t, ?_⟩
      ext i
      fin_cases i <;> simp

private theorem diagonalU (z : Coord F) :
    ((∃ a b : F, a • ![1, 0, 0] + b • ![0, 0, 1] = z) ∧
      (∃ c d : F, c • ![0, 1, 0] + d • ![1, 1, 1] = z)) ↔
    ∃ t : F, t • ![1, 0, 1] = z := by
  constructor
  · rintro ⟨⟨a, b, hl⟩, ⟨c, d, hr⟩⟩
    have hl1 := congrFun hl (1 : Fin 3)
    have hr0 := congrFun hr (0 : Fin 3)
    have hr2 := congrFun hr (2 : Fin 3)
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail, Function.comp_apply,
      Fin.succ_zero_eq_one, mul_one, mul_zero, zero_add, add_zero] at *
    refine ⟨d, ?_⟩
    ext i
    fin_cases i <;> simp
    · linear_combination hr0
    · linear_combination hl1
    · linear_combination hr2
  · rintro ⟨t, rfl⟩
    constructor
    · refine ⟨t, t, ?_⟩
      ext i
      fin_cases i <;> simp
    · refine ⟨-t, t, ?_⟩
      ext i
      fin_cases i <;> simp

private theorem diagonalV (z : Coord F) :
    ((∃ a b : F, a • ![1, 0, 0] + b • ![1, 1, 1] = z) ∧
      (∃ c d : F, c • ![0, 1, 0] + d • ![0, 0, 1] = z)) ↔
    ∃ t : F, t • ![0, 1, 1] = z := by
  constructor
  · rintro ⟨⟨a, b, hl⟩, ⟨c, d, hr⟩⟩
    have hl1 := congrFun hl (1 : Fin 3)
    have hl2 := congrFun hl (2 : Fin 3)
    have hr0 := congrFun hr (0 : Fin 3)
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail, Function.comp_apply,
      Fin.succ_zero_eq_one, mul_one, mul_zero, zero_add, add_zero] at *
    refine ⟨b, ?_⟩
    ext i
    fin_cases i <;> simp
    · linear_combination hr0
    · linear_combination hl1
    · linear_combination hl2
  · rintro ⟨t, rfl⟩
    constructor
    · refine ⟨-t, t, ?_⟩
      ext i
      fin_cases i <;> simp
    · refine ⟨t, t, ?_⟩
      ext i
      fin_cases i <;> simp

private theorem diagonalH (z : Coord F) :
    ((∃ a b : F, a • ![1, 0, 0] + b • ![0, 1, 0] = z) ∧
      (∃ c d : F, c • ![1, 0, 1] + d • ![0, 1, 1] = z)) ↔
    ∃ t : F, t • ![1, -1, 0] = z := by
  constructor
  · rintro ⟨⟨a, b, hl⟩, ⟨c, d, hr⟩⟩
    have hl2 := congrFun hl (2 : Fin 3)
    have hr0 := congrFun hr (0 : Fin 3)
    have hr1 := congrFun hr (1 : Fin 3)
    have hr2 := congrFun hr (2 : Fin 3)
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail, Function.comp_apply,
      Fin.succ_zero_eq_one, mul_one, mul_zero, zero_add, add_zero] at *
    refine ⟨c, ?_⟩
    ext i
    fin_cases i <;> simp
    · linear_combination hr0
    · linear_combination hr1 - hr2 + hl2
    · linear_combination hl2
  · rintro ⟨t, rfl⟩
    constructor
    · refine ⟨t, -t, ?_⟩
      ext i
      fin_cases i <;> simp
    · refine ⟨t, -t, ?_⟩
      ext i
      fin_cases i <;> simp


private abbrev fromCoords (e : M ≃ₗ[F] Coord F) (x : Coord F) (hx : x ≠ 0) :
    Projectivization F M :=
  Projectivization.mk F (e.symm x) (map_zero e.symm ▸ e.symm.injective.ne hx)

private theorem fromCoords_eq_iff (e : M ≃ₗ[F] Coord F)
    {x y : Coord F} {hx : x ≠ 0} {hy : y ≠ 0} :
    fromCoords e x hx = fromCoords e y hy ↔ ∃ t : F, t • y = x := by
  rw [fromCoords, fromCoords, Projectivization.mk_eq_mk_iff']
  exact exists_congr fun t => ⟨fun h => by simpa using congrArg e h,
    fun h => by simpa using congrArg e.symm h⟩

private theorem nonzero_of_one {x : Coord F} (i : Fin 3) (h : x i = 1) : x ≠ 0 :=
  fun he => one_ne_zero (h.symm.trans (congrFun he i))

private abbrev coordA (e : M ≃ₗ[F] Coord F) :=
  fromCoords e ![1, 0, 0] (nonzero_of_one 0 rfl)
private abbrev coordB (e : M ≃ₗ[F] Coord F) :=
  fromCoords e ![0, 1, 0] (nonzero_of_one 1 rfl)
private abbrev coordC (e : M ≃ₗ[F] Coord F) :=
  fromCoords e ![0, 0, 1] (nonzero_of_one 2 rfl)
private abbrev coordD (e : M ≃ₗ[F] Coord F) :=
  fromCoords e ![1, 1, 1] (nonzero_of_one 0 rfl)
private abbrev coordE (e : M ≃ₗ[F] Coord F) :=
  fromCoords e ![1, 1, 0] (nonzero_of_one 0 rfl)
private abbrev coordU (e : M ≃ₗ[F] Coord F) :=
  fromCoords e ![1, 0, 1] (nonzero_of_one 0 rfl)
private abbrev coordV (e : M ≃ₗ[F] Coord F) :=
  fromCoords e ![0, 1, 1] (nonzero_of_one 1 rfl)
private abbrev coordH (e : M ≃ₗ[F] Coord F) :=
  fromCoords e ![1, -1, 0] (nonzero_of_one 0 rfl)

private theorem exists_quadrangle_coordinates {p : Fin 4 → Projectivization F M}
    (hp : IsFrame (n := 2) p) :
    ∃ e : M ≃ₗ[F] Coord F,
      coordA e = p 0 ∧ coordB e = p 1 ∧ coordC e = p 2 ∧ coordD e = p 3 := by
  obtain ⟨b, _, hb, hd⟩ := normalized_frame_basis hp
  have he (i : Fin 3) : b.equivFun.symm (fun j => if i = j then 1 else 0) = b i := by
    apply b.equivFun.injective
    ext j
    rw [LinearEquiv.apply_symm_apply, b.equivFun_self]
  have hA : b.equivFun.symm ![1, 0, 0] = b 0 :=
    (congrArg b.equivFun.symm (by ext j; fin_cases j <;> simp : _)).trans (he 0)
  have hB : b.equivFun.symm ![0, 1, 0] = b 1 :=
    (congrArg b.equivFun.symm (by ext j; fin_cases j <;> simp : _)).trans (he 1)
  have hC : b.equivFun.symm ![0, 0, 1] = b 2 :=
    (congrArg b.equivFun.symm (by ext j; fin_cases j <;> simp : _)).trans (he 2)
  have hD : b.equivFun.symm ![1, 1, 1] = ∑ i, b i := by
    rw [b.equivFun_symm_apply]
    apply Finset.sum_congr rfl
    intro i _
    fin_cases i <;> exact one_smul F _
  refine ⟨b.equivFun, ?_, ?_, ?_, ?_⟩
  · exact (Projectivization.mk_eq_mk_iff' F _ _ _ _).mpr ⟨1, by simpa using hA.symm⟩ |>.trans (hb 0)
  · exact (Projectivization.mk_eq_mk_iff' F _ _ _ _).mpr ⟨1, by simpa using hB.symm⟩ |>.trans (hb 1)
  · exact (Projectivization.mk_eq_mk_iff' F _ _ _ _).mpr ⟨1, by simpa using hC.symm⟩ |>.trans (hb 2)
  · exact (Projectivization.mk_eq_mk_iff' F _ _ _ _).mpr ⟨1, by simpa using hD.symm⟩ |>.trans hd

private theorem coordA_ne_coordB (e : M ≃ₗ[F] Coord F) : coordA e ≠ coordB e := by
  intro h
  obtain ⟨t, ht⟩ := fromCoords_eq_iff e |>.mp h
  have := congrFun ht (0 : Fin 3)
  simp at this

private theorem coordU_ne_coordV (e : M ≃ₗ[F] Coord F) : coordU e ≠ coordV e := by
  intro h
  obtain ⟨t, ht⟩ := fromCoords_eq_iff e |>.mp h
  have := congrFun ht (0 : Fin 3)
  simp at this

private theorem diagonal_collinear [FiniteDimensional F M] (e : M ≃ₗ[F] Coord F) :
    (∃ L : Submodule F M, IsLine L ∧ coordE e ∈ pointSet L ∧
      coordU e ∈ pointSet L ∧ coordV e ∈ pointSet L) ↔ CharP F 2 := by
  rw [collinear_iff_mem_join (coordU_ne_coordV e), CharP.charP_iff_prime_eq_zero Nat.prime_two]
  rw [coordE, fromCoords, Projectivization.submodule_mk, Submodule.span_singleton_le_iff_mem,
    mem_join_coords]
  simp only [LinearEquiv.apply_symm_apply, Nat.cast_ofNat]
  constructor
  · rintro ⟨a, b, h⟩
    have h₀ : a = 1 := by simpa using congrFun h (0 : Fin 3)
    have h₁ : b = 1 := by simpa using congrFun h (1 : Fin 3)
    have h₂ : a + b = 0 := by simpa using congrFun h (2 : Fin 3)
    rwa [h₀, h₁, one_add_one_eq_two] at h₂
  · intro h
    refine ⟨1, 1, ?_⟩
    ext i
    fin_cases i <;> simp [one_add_one_eq_two, h]

private theorem mem_coordAB (e : M ≃ₗ[F] Coord F) (x : M) :
    x ∈ join (coordA e) (coordB e) ↔ e x 2 = 0 := by
  rw [mem_join_coords]
  constructor
  · rintro ⟨a, b, h⟩
    simpa using (congrFun h (2 : Fin 3)).symm
  · intro h
    refine ⟨e x 0, e x 1, ?_⟩
    ext i
    fin_cases i <;> simp [h]

/-- Coordinates on AB with its first endpoint at infinity. -/
private noncomputable def coordABEquiv (e : M ≃ₗ[F] Coord F) :
    (Fin 2 → F) ≃ₗ[F] join (coordA e) (coordB e) := by
  let f : (Fin 2 → F) →ₗ[F] join (coordA e) (coordB e) :=
    { toFun := fun t => ⟨e.symm ![t 1, t 0, 0], by rw [mem_coordAB]; simp⟩
      map_add' := fun x y => by
        apply Subtype.ext
        apply e.injective
        simp only [Submodule.coe_add, map_add, LinearEquiv.apply_symm_apply]
        ext i
        fin_cases i <;> simp
      map_smul' := fun a x => by
        apply Subtype.ext
        apply e.injective
        simp only [Submodule.coe_smul, map_smul, LinearEquiv.apply_symm_apply,
          RingHom.id_apply]
        ext i
        fin_cases i <;> simp }
  refine LinearEquiv.ofBijective f ⟨?_, ?_⟩
  · intro x y h
    have he : (![x 1, x 0, 0] : Coord F) = ![y 1, y 0, 0] :=
      e.symm.injective (congrArg Subtype.val h)
    ext i
    fin_cases i
    · exact congrFun he (1 : Fin 3)
    · exact congrFun he (0 : Fin 3)
  · intro x
    refine ⟨![(e x) 1, (e x) 0], ?_⟩
    have hz := (mem_coordAB e x).mp x.property
    apply Subtype.ext
    apply e.injective
    change e (e.symm ![_ , _, _]) = e x
    rw [LinearEquiv.apply_symm_apply]
    ext i
    fin_cases i
    · rfl
    · rfl
    · exact hz.symm

open private projectivity_symm_apply_apply from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO03_C02_05

private theorem coord_crossRatio [FiniteDimensional F M] (e : M ≃ₗ[F] Coord F)
    (hchar : ¬ CharP F 2) :
    Function.Injective (![coordA e, coordB e, coordE e, coordH e] : Fin 4 → Projectivization F M) ∧
      ∃ q : Fin 4 → Projectivization F (join (coordA e) (coordB e)),
        (∀ i, Projectivization.map _ (Submodule.subtype_injective _) (q i) =
          (![coordA e, coordB e, coordE e, coordH e] : Fin 4 → Projectivization F M) i) ∧
        crossRatio (q ∘ Fin.castSucc) (q (Fin.last 3)) = some (-1) := by
  let L := join (coordA e) (coordB e)
  let f := coordABEquiv e
  let values : Fin 4 → Option F := ![none, some 0, some 1, some (-1)]
  let q : Fin 4 → Projectivization F L :=
    fun i => projectivity f (linePoint (values i))
  have hn : (-1 : F) ≠ 1 := by
    intro h
    apply hchar
    rw [CharP.charP_iff_prime_eq_zero Nat.prime_two]
    exact one_add_one_eq_two.symm.trans (neg_eq_iff_add_eq_zero.mp h)
  have hval : Function.Injective values := by
    intro i j h
    fin_cases i <;> fin_cases j <;>
      simp [values, zero_ne_one, one_ne_zero, hn, Ne.symm hn] at h ⊢
  have hq : Function.Injective q :=
    (projectivity_bijective f).injective.comp (linePoint_bijective.injective.comp hval)
  let inc := Projectivization.map L.subtype L.subtype_injective
  have himage (i : Fin 4) : inc (q i) =
      (![coordA e, coordB e, coordE e, coordH e] : Fin 4 → Projectivization F M) i := by
    fin_cases i
    case' «0» => change inc (projectivity f (linePoint none)) = coordA e
    case' «1» => change inc (projectivity f (linePoint (some 0))) = coordB e
    case' «2» => change inc (projectivity f (linePoint (some 1))) = coordE e
    case' «3» => change inc (projectivity f (linePoint (some (-1)))) = coordH e
    all_goals
      first | rw [linePoint_none] | rw [linePoint_some]
    all_goals
      rw [projectivity_mk]
      unfold inc
      rw [Projectivization.map_mk]
    all_goals try rfl
    apply (Projectivization.mk_eq_mk_iff' F _ _ _ _).mpr
    refine ⟨-1, ?_⟩
    change (-1 : F) • e.symm ![1, -1, 0] = e.symm ![-1, 1, 0]
    apply e.injective
    rw [map_smul, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
    ext j
    fin_cases j <;> simp
  refine ⟨?_, q, himage, ?_⟩
  · intro i j hij
    apply hq
    exact (Projectivization.map_injective _ L.subtype_injective)
      ((himage i).trans (hij.trans (himage j).symm))
  have hL : Module.finrank F L = 2 :=
    (line_through_points _ _ (coordA_ne_coordB e)).1
  have hnorm : NormalizesLineTriple (q ∘ Fin.castSucc) (projectivity f.symm) := by
    refine ⟨⟨f.symm, rfl⟩, fun i => ?_⟩
    change projectivity f.symm (projectivity f (linePoint (values i.castSucc))) = _
    rw [projectivity_symm_apply_apply]
    fin_cases i <;> rfl
  apply linePoint_bijective.injective
  rw [crossRatio_at_normalization hL _ (hq.comp (Fin.castSucc_injective 3)) _ hnorm]
  exact projectivity_symm_apply_apply f (linePoint (some (-1)))

/-- The complete quadrangle construction, including its degeneration in characteristic two. -/
theorem harmonic_quadrangle : HarmonicSpec.harmonicQuadrangle := by
  intro F M _ _ _ p hp
  have hfin : Module.finrank F M = 3 := hp.2.1
  let : FiniteDimensional F M := FiniteDimensional.of_finrank_pos (by rw [hfin]; decide)
  obtain ⟨e, hA, hB, hC, hD⟩ := exists_quadrangle_coordinates hp
  rw [← hA, ← hB, ← hC, ← hD]
  unfold HarmonicSpec.quadrangleConclusion
  refine ⟨coordE e, coordU e, coordV e, coordH e, ?_, ?_, ?_, ?_,
    diagonal_collinear e, ?_, coord_crossRatio e⟩
  · exact meet_coords e diagonalE
  · exact meet_coords e diagonalU
  · exact meet_coords e diagonalV
  · exact meet_coords e diagonalH
  · intro h
    have htwo : (2 : F) = 0 := (CharP.charP_iff_prime_eq_zero Nat.prime_two).mp h
    have hn : (-1 : F) = 1 := neg_eq_iff_add_eq_zero.mpr (one_add_one_eq_two.trans htwo)
    apply (fromCoords_eq_iff e).mpr
    refine ⟨1, ?_⟩
    simp [hn]

end JointGeometry.Projective
