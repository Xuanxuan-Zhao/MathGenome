import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO03_Quadrics
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO03_StandardConic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.Tactic.LinearCombination

namespace JointGeometry.StandardConic

open Matrix StandardConicSpec

variable {K : Type*} [Field K]

@[simp]
theorem parametrization_mk : StandardConicSpec.parametrizationMk := by
  intro K _ s hs
  rfl

@[simp]
theorem mem_standardLocus_mk (v : Fin 3 → K) (hv : v ≠ 0) :
    Projectivization.mk K v hv ∈ standardLocus K ↔ standardEval v = 0 := by
  constructor
  · rintro ⟨w, hw, he, hQ⟩
    obtain ⟨a, ha⟩ := (Projectivization.mk_eq_mk_iff K w v hw hv).mp he
    change (a : K) • v = w at ha
    have hscale : standardEval ((a : K) • v) = (a : K) ^ 2 * standardEval v := by
      simp only [standardEval, Pi.smul_apply, smul_eq_mul]
      ring
    rw [← ha, hscale] at hQ
    exact (mul_eq_zero.mp hQ).resolve_left (pow_ne_zero _ a.ne_zero)
  · exact fun h => ⟨v, hv, rfl, h⟩

/-- The quadratic coordinate map gives each point of the standard conic a unique parameter. -/
theorem parametrization_bijective : StandardConicSpec.parametrizationBijective := by
  intro K _
  constructor
  · intro p q hpq
    induction p using Projectivization.ind with
    | h u hu =>
      induction q using Projectivization.ind with
      | h v hv =>
        rw [parametrization_mk, parametrization_mk] at hpq
        obtain ⟨a, ha⟩ := (Projectivization.mk_eq_mk_iff K _ _ _ _).mp hpq
        have h0 : (a : K) * v 0 ^ 2 = u 0 ^ 2 := congrFun ha 0
        have h1 : (a : K) * (v 0 * v 1) = u 0 * u 1 := congrFun ha 1
        apply (Projectivization.mk_eq_mk_iff' K _ _ _ _).mpr
        by_cases hv0 : v 0 = 0
        · have hu0 : u 0 = 0 := by simpa [hv0] using h0.symm
          have hv1 : v 1 ≠ 0 := by
            intro hz
            apply hv
            funext i
            fin_cases i
            · exact hv0
            · exact hz
          refine ⟨u 1 / v 1, ?_⟩
          funext i
          fin_cases i
          · change (u 1 / v 1) * v 0 = u 0
            simp [hv0, hu0]
          · exact div_mul_cancel₀ _ hv1
        · have hu0 : u 0 ≠ 0 := by
            intro hz
            rw [hz, zero_pow (by decide)] at h0
            exact (mul_ne_zero a.ne_zero (pow_ne_zero _ hv0)) h0
          have hcross : u 0 * u 1 * v 0 = u 0 ^ 2 * v 1 := by
            linear_combination v 1 * h0 - v 0 * h1
          have heq : u 1 * v 0 = u 0 * v 1 := by
            apply mul_left_cancel₀ hu0
            linear_combination hcross
          refine ⟨u 0 / v 0, ?_⟩
          funext i
          fin_cases i
          · exact div_mul_cancel₀ _ hv0
          · change (u 0 / v 0) * v 1 = u 1
            rw [div_mul_eq_mul_div, div_eq_iff hv0, heq]
  · ext p
    induction p using Projectivization.ind with
    | h v hv =>
      rw [mem_standardLocus_mk]
      constructor
      · rintro ⟨s, hs⟩
        induction s using Projectivization.ind with
        | h w hw =>
          rw [parametrization_mk] at hs
          rw [← mem_standardLocus_mk v hv, ← hs, mem_standardLocus_mk]
          change w 0 ^ 2 * w 1 ^ 2 - (w 0 * w 1) ^ 2 = 0
          ring
      · intro hQ
        have heq : v 0 * v 2 = v 1 ^ 2 := sub_eq_zero.mp hQ
        by_cases h0 : v 0 = 0
        · have h1 : v 1 = 0 := by simpa [h0] using heq.symm
          let w : Fin 2 → K := ![0, 1]
          have hw : w ≠ 0 := by
            intro h
            exact one_ne_zero (congrFun h 1 : (1 : K) = 0)
          refine ⟨Projectivization.mk K w hw, ?_⟩
          rw [parametrization_mk, eq_comm]
          apply (Projectivization.mk_eq_mk_iff' K _ _ _ _).mpr
          refine ⟨v 2, ?_⟩
          funext i
          fin_cases i
          · change v 2 * 0 ^ 2 = v 0
            simp [h0]
          · change v 2 * (0 * 1) = v 1
            simp [h1]
          · change v 2 * 1 ^ 2 = v 2
            simp
        · let w : Fin 2 → K := ![v 0, v 1]
          have hw : w ≠ 0 := fun h => h0 (congrFun h 0)
          refine ⟨Projectivization.mk K w hw, ?_⟩
          rw [parametrization_mk]
          apply (Projectivization.mk_eq_mk_iff' K _ _ _ _).mpr
          refine ⟨v 0, ?_⟩
          funext i
          fin_cases i
          · exact (pow_two (v 0)).symm
          · rfl
          · exact heq

private theorem split_two (s : Fin 2 → K) :
    s = s 0 • (![1, 0] : Fin 2 → K) + s 1 • (![0, 1] : Fin 2 → K) := by
  funext i
  fin_cases i
  · change s 0 = s 0 * 1 + s 1 * 0
    ring
  · change s 1 = s 0 * 0 + s 1 * 1
    ring

private theorem parameterMatrix_apply (e : (Fin 2 → K) ≃ₗ[K] (Fin 2 → K))
    (s : Fin 2 → K) :
    (parameterMatrix e).mulVecLin (quadraticCoordinates s) = quadraticCoordinates (e s) := by
  have h : e s = s 0 • e ![1, 0] + s 1 • e ![0, 1] := by
    conv_lhs => rw [split_two s]
    rw [map_add, LinearEquiv.map_smul, LinearEquiv.map_smul]
  funext i
  change ((parameterMatrix e) *ᵥ quadraticCoordinates s) i = _
  rw [h, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  fin_cases i <;>
    simp [parameterMatrix, quadraticCoordinates, Fin.mk_one] <;> ring

private theorem linearMap_ext_quadraticCoordinates
    {f g : (Fin 3 → K) →ₗ[K] (Fin 3 → K)}
    (h : ∀ s, f (quadraticCoordinates s) = g (quadraticCoordinates s)) : f = g := by
  let u : Fin 3 → K := quadraticCoordinates ![1, 0]
  let v : Fin 3 → K := quadraticCoordinates ![0, 1]
  let w : Fin 3 → K := quadraticCoordinates ![1, 1]
  have hu : f u = g u := h _
  have hv : f v = g v := h _
  have hw : f w = g w := h _
  apply LinearMap.ext
  intro s
  have hs : s = (s 0 - s 1) • u + s 1 • w + (s 2 - s 1) • v := by
    funext i
    fin_cases i
    · change s 0 = (s 0 - s 1) * (1 ^ 2) + s 1 * (1 ^ 2) + (s 2 - s 1) * (0 ^ 2)
      ring
    · change s 1 = (s 0 - s 1) * (1 * 0) + s 1 * (1 * 1) + (s 2 - s 1) * (0 * 1)
      ring
    · change s 2 = (s 0 - s 1) * (0 ^ 2) + s 1 * (1 ^ 2) + (s 2 - s 1) * (1 ^ 2)
      ring
  conv_lhs => rw [hs]
  conv_rhs => rw [hs]
  simp only [map_add, map_smul, hu, hv, hw]

/-- The induced map on the plane has an inverse obtained from the inverse parameter change. -/
theorem parameter_change : StandardConicSpec.parameterChange := by
  intro K _ e
  let f := (parameterMatrix e).mulVecLin
  let g := (parameterMatrix e.symm).mulVecLin
  have hf (s) : f (quadraticCoordinates s) = quadraticCoordinates (e s) :=
    parameterMatrix_apply e s
  have hg (s) : g (quadraticCoordinates s) = quadraticCoordinates (e.symm s) :=
    parameterMatrix_apply e.symm s
  have hgf : g.comp f = LinearMap.id := by
    apply linearMap_ext_quadraticCoordinates
    intro s
    simp only [LinearMap.comp_apply, LinearMap.id_apply, hf, hg, e.symm_apply_apply]
  have hinj : Function.Injective f := by
    intro x y h
    have he := congrArg g h
    change (g.comp f) x = (g.comp f) y at he
    simpa only [hgf, LinearMap.id_apply] using he
  let E := LinearEquiv.ofInjectiveEndo f hinj
  refine ⟨E, rfl, hf, ?_⟩
  intro p
  induction p using Projectivization.ind with
  | h s hs =>
    unfold ProjectiveSpec.projectivity
    rw [parametrization_mk, Projectivization.map_mk, Projectivization.map_mk, parametrization_mk]
    apply (Projectivization.mk_eq_mk_iff' K _ _ _ _).mpr
    refine ⟨1, ?_⟩
    change (1 : K) • quadraticCoordinates (e s) = f (quadraticCoordinates s)
    rw [one_smul, hf]


open Quadrics

local notation "V" => Fin 3 → K

private def pairingLinear (H : HomogeneousQuadric K (Fin 3)) (a : V) : V →ₗ[K] K :=
  (dotProductBilin K K a).comp (H : Matrix (Fin 3) (Fin 3) K).mulVecLin

@[simp] private theorem pairingLinear_apply (H : HomogeneousQuadric K (Fin 3)) (a v : V) :
    pairingLinear H a v = pairing H a v := rfl

private theorem pairing_separates (H : HomogeneousQuadric K (Fin 3))
    (hH : IsNonsingular H) {v : V} (hv : ∀ w, pairing H w v = 0) : v = 0 := by
  apply Matrix.mulVec_injective_of_isUnit hH
  rw [Matrix.mulVec_zero]
  apply dotProduct_eq_zero
  intro w
  rw [dotProduct_comm]
  exact hv w

private def coordinateMap (a b c : V) : V →ₗ[K] V :=
  ((LinearMap.proj 0).smulRight a + (LinearMap.proj 1).smulRight b) +
    (LinearMap.proj 2).smulRight c

@[simp] private theorem coordinateMap_apply (a b c v : V) :
    coordinateMap a b c v = v 0 • a + v 1 • b + v 2 • c := rfl

private theorem coordinateMap_injective (H : HomogeneousQuadric K (Fin 3))
    {a b c : V} (ha : pairing H a a = 0) (hc : pairing H c c = 0)
    (hac : pairing H a c ≠ 0) (hab : pairing H a b = 0) (hcb : pairing H c b = 0)
    (hb : b ≠ 0) : Function.Injective (coordinateMap a b c) := by
  apply (LinearMap.ker_eq_bot).mp
  rw [Submodule.eq_bot_iff]
  intro v hv
  have h : coordinateMap a b c v = 0 := LinearMap.mem_ker.mp hv
  have h0 : v 0 = 0 := by
    have hp := congrArg (pairingLinear H c) h
    simp only [coordinateMap_apply, map_add, map_smul, pairingLinear_apply,
      pairing_comm H c a, hcb, hc, smul_eq_mul, mul_zero, add_zero, map_zero] at hp
    exact (mul_eq_zero.mp hp).resolve_right hac
  have h2 : v 2 = 0 := by
    have hp := congrArg (pairingLinear H a) h
    simp only [coordinateMap_apply, map_add, map_smul, pairingLinear_apply,
      ha, hab, smul_eq_mul, mul_zero, add_zero, zero_add, map_zero] at hp
    exact (mul_eq_zero.mp hp).resolve_right hac
  have h1 : v 1 = 0 := by
    simp only [coordinateMap_apply, h0, h2, zero_smul, zero_add, add_zero] at h
    exact (smul_eq_zero.mp h).resolve_right hb
  funext i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2

/-- An isotropic pair and a vector orthogonal to it give the standard conic equation. -/
theorem normal_form : StandardConicSpec.normalForm := by
  intro K _ h2 H hH hP
  obtain ⟨p, a, ha, _, hQa⟩ := hP
  change pairing H a a = 0 at hQa
  have hex : ∃ r : Fin 3 → K, pairing H a r ≠ 0 := by
    by_contra! h
    exact ha (pairing_separates H hH (fun w => (pairing_comm H w a).trans (h w)))
  obtain ⟨r, hr⟩ := hex
  let k := -(pairing H r r / (2 * pairing H a r))
  let c := r + k • a
  have hac : pairing H a c = pairing H a r := by
    change pairingLinear H a (r + k • a) = _
    rw [map_add, map_smul, pairingLinear_apply, pairingLinear_apply, hQa, smul_zero, add_zero]
  have hQc : pairing H c c = 0 := by
    change homogeneousEval H (r + k • a) = 0
    rw [linearTerm_expansion, linearTerm_apply, pairing_comm H r a]
    change pairing H r r + k * (2 * pairing H a r) + k ^ 2 * pairing H a a = 0
    rw [hQa, mul_zero, add_zero]
    unfold k
    rw [neg_mul, div_mul_cancel₀ _ (mul_ne_zero h2 hr), add_neg_cancel]
  -- The two orthogonality equations in three variables have a nonzero solution.
  let F : (Fin 3 → K) →ₗ[K] (Fin 2 → K) :=
    LinearMap.pi (fun i => Fin.cases (pairingLinear H a) (fun _ => pairingLinear H c) i)
  have hF : F.ker ≠ ⊥ := by
    apply LinearMap.ker_ne_bot_of_finrank_lt
    simp
  obtain ⟨b, hbF, hb⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hF
  have hab : pairing H a b = 0 := congrFun (LinearMap.mem_ker.mp hbF) 0
  have hcb : pairing H c b = 0 := congrFun (LinearMap.mem_ker.mp hbF) 1
  have hnac : pairing H a c ≠ 0 := hac ▸ hr
  have hL := coordinateMap_injective H hQa hQc hnac hab hcb hb
  let L := LinearEquiv.ofInjectiveEndo (coordinateMap a b c) hL
  -- If the orthogonal vector were isotropic, it would pair to zero with the entire basis.
  have hQb : pairing H b b ≠ 0 := by
    intro hbb
    apply hb
    apply pairing_separates H hH
    intro w
    obtain ⟨v, rfl⟩ := L.surjective w
    rw [pairing_comm H (L v) b]
    change pairingLinear H b (coordinateMap a b c v) = 0
    simp only [coordinateMap_apply, map_add, map_smul, pairingLinear_apply,
      pairing_comm H b a, pairing_comm H b c, hab, hbb, hcb, smul_zero, add_zero]
  let m := -pairing H b b
  have hm : m ≠ 0 := neg_ne_zero.mpr hQb
  let d := m / (2 * pairing H a c)
  have hd : d ≠ 0 := div_ne_zero hm (mul_ne_zero h2 hnac)
  let c' := d • c
  have hac' : pairing H a c' = d * pairing H a c := by
    change pairingLinear H a (d • c) = _
    rw [map_smul, pairingLinear_apply, smul_eq_mul]
  have hc'b : pairing H c' b = 0 := by
    rw [pairing_comm]
    change pairingLinear H b (d • c) = 0
    simp [pairing_comm H b c, hcb]
  have hc'c' : pairing H c' c' = 0 := by
    change homogeneousEval H (d • c) = 0
    rw [homogeneousEval_smul]
    change d ^ 2 * pairing H c c = 0
    rw [hQc, mul_zero]
  have hE := coordinateMap_injective H hQa hc'c' (hac' ▸ mul_ne_zero hd hnac) hab hc'b hb
  let E := LinearEquiv.ofInjectiveEndo (coordinateMap a b c') hE
  have hcoeff : 2 * pairing H a c' = m := by
    rw [hac']
    change 2 * ((m / (2 * pairing H a c)) * pairing H a c) = m
    rw [mul_left_comm, div_mul_cancel₀ _ (mul_ne_zero h2 hnac)]
  have heval (v : Fin 3 → K) :
      homogeneousEval H (E v) = m * standardEval v := by
    change pairing H (coordinateMap a b c' v) (coordinateMap a b c' v) = _
    have add_left (x y z : Fin 3 → K) :
        pairing H (x + y) z = pairing H x z + pairing H y z :=
      add_dotProduct _ _ _
    have smul_left (t : K) (x y : Fin 3 → K) :
        pairing H (t • x) y = t * pairing H x y :=
      smul_dotProduct _ _ _
    change pairingLinear H (coordinateMap a b c' v) (coordinateMap a b c' v) = _
    simp only [coordinateMap_apply, map_add, map_smul, pairingLinear_apply, smul_eq_mul,
      add_left, smul_left, hQa, hc'c', hab, hc'b, pairing_comm H b a,
      pairing_comm H b c', pairing_comm H c' a, mul_zero, zero_add, add_zero]
    have hbcoef : pairing H b b = -m := (neg_neg _).symm
    rw [hbcoef]
    unfold standardEval
    linear_combination (v 0 * v 2) * hcoeff
  refine ⟨E, m, hm, heval, ?_⟩
  intro p
  induction p using Projectivization.ind with
  | h v hv =>
    unfold ProjectiveSpec.projectivity
    rw [Projectivization.map_mk, mem_zeroLocus_mk, mem_standardLocus_mk]
    change homogeneousEval H (E v) = 0 ↔ _
    rw [heval, mul_eq_zero]
    simp [hm]

end JointGeometry.StandardConic
