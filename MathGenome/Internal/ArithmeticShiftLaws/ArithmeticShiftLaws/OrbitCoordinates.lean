import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.OrbitCoordinates
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.LocalFactors
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.UnitLog
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.TorusSubgroups
import Mathlib.Topology.Algebra.Group.Units

open ComplexShiftLimits
open scoped BigOperators

namespace ArithmeticShiftLaws.OrbitCoordinates

noncomputable section

abbrev GStar := OrbitCoordinatesSpec.GStar

abbrev reduce := @OrbitCoordinatesSpec.reduce

abbrev principalLift := @OrbitCoordinatesSpec.principalLift

abbrev size := @OrbitCoordinatesSpec.size

abbrev unitClass := @OrbitCoordinatesSpec.unitClass

theorem principalLiftLaws : OrbitCoordinatesSpec.principalLiftLaws := by
  intro a b
  refine ⟨measurable_fst.prodMk (Measurable.of_eval fun i => ?_), ?_, ?_⟩
  · exact Complex.measurable_arg.comp (measurable_subtype_coe.comp
      (AddCircle.homeomorphCircle'.continuous.measurable.comp
        ((measurable_pi_apply i).comp measurable_snd)))
  · intro x
    refine Prod.ext rfl (funext fun i => ?_)
    apply AddCircle.homeomorphCircle'.injective
    exact Circle.exp_arg (AddCircle.homeomorphCircle' (x.2 i))
  · intro x i
    exact ⟨Complex.neg_pi_lt_arg _, Complex.arg_le_pi _⟩

/-- For a group homomorphism into units, continuity of the value implies continuity
of the unit, since the inverse value is obtained by precomposing with inversion. -/
private theorem continuous_units {G A : Type*} [Group G] [TopologicalSpace G] [ContinuousInv G]
    [Monoid A] [TopologicalSpace A] (f : G →* Aˣ)
    (hf : Continuous fun x => (f x : A)) : Continuous f :=
  Units.continuous_iff.mpr ⟨hf, by simpa only [map_inv, Function.comp_def] using hf.comp continuous_inv⟩

private def polarValue (x : Multiplicative ℝ × Circle) : ℂ :=
  (Real.exp x.1.toAdd : ℂ) * (x.2 : ℂ)

private def polarUnit (x : Multiplicative ℝ × Circle) : ℂˣ :=
  Units.mk0 (polarValue x) (mul_ne_zero
    (Complex.ofReal_ne_zero.mpr (Real.exp_ne_zero _)) (Circle.coe_ne_zero _))

private theorem norm_polarValue (x : Multiplicative ℝ × Circle) :
    ‖polarValue x‖ = Real.exp x.1.toAdd := by
  simp [polarValue]

private def polarPhase (z : ℂˣ) : Circle :=
  ⟨(z : ℂ) / (‖(z : ℂ)‖ : ℂ), by
    change _ ∈ Metric.sphere (0 : ℂ) 1
    rw [mem_sphere_zero_iff_norm]
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)]
    exact div_self (norm_ne_zero_iff.mpr z.ne_zero)⟩

/-- Polar coordinates with logarithmic radius on the nonzero complex numbers. -/
private def polarCoordinates : ℂˣ ≃ₜ* Multiplicative ℝ × Circle := by
  let f : Multiplicative ℝ × Circle →* ℂˣ :=
    { toFun := polarUnit
      map_one' := by apply Units.ext; simp [polarUnit, polarValue]
      map_mul' := by
        intro x y
        apply Units.ext
        change polarValue (x * y) = polarValue x * polarValue y
        change (Real.exp (x.1.toAdd + y.1.toAdd) : ℂ) * ((x.2 : ℂ) * y.2) = _
        simp only [polarValue, Real.exp_add, Complex.ofReal_mul]
        ac_rfl }
  let g (z : ℂˣ) : Multiplicative ℝ × Circle :=
    (Multiplicative.ofAdd (Real.log ‖(z : ℂ)‖), polarPhase z)
  have hg₁ : Function.LeftInverse g f := by
    intro x
    refine Prod.ext ?_ (Subtype.ext ?_)
    · change Multiplicative.ofAdd (Real.log ‖polarValue x‖) = x.1
      rw [norm_polarValue, Real.log_exp]
      rfl
    · change polarValue x / (‖polarValue x‖ : ℂ) = _
      rw [norm_polarValue, polarValue, mul_div_cancel_left₀]
      exact Complex.ofReal_ne_zero.mpr (Real.exp_ne_zero _)
  have hg₂ : Function.RightInverse g f := by
    intro z
    apply Units.ext
    change (Real.exp (Real.log ‖(z : ℂ)‖) : ℂ) * ((z : ℂ) / (‖(z : ℂ)‖ : ℂ)) = _
    rw [Real.exp_log (norm_pos_iff.mpr z.ne_zero), mul_div_cancel₀]
    exact Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr z.ne_zero)
  let e : (Multiplicative ℝ × Circle) ≃* ℂˣ :=
    { f with invFun := g, left_inv := hg₁, right_inv := hg₂ }
  refine ContinuousMulEquiv.symm { e with continuous_toFun := ?_, continuous_invFun := ?_ }
  · apply continuous_units f
    change Continuous polarValue
    exact (Complex.continuous_ofReal.comp (Real.continuous_exp.comp continuous_fst)).mul
      (continuous_subtype_val.comp continuous_snd)
  · change Continuous g
    have hr : Continuous (fun z : ℂˣ => Real.log ‖(z : ℂ)‖) :=
      (continuous_norm.comp Units.continuous_val).log (fun z => norm_ne_zero_iff.mpr z.ne_zero)
    refine hr.prodMk ?_
    · apply Continuous.subtype_mk
      exact Units.continuous_val.div
        (Complex.continuous_ofReal.comp (continuous_norm.comp Units.continuous_val))
        (fun z => Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr z.ne_zero))

section Local

variable {A : Type*} [CommRing A] [Algebra ℂ A] [FiniteDimensional ℂ A]
  [TopologicalSpace A] [IsModuleTopology ℂ A]

private abbrev scalarKernel (χ : A →ₐ[ℂ] ℂ) := RingHom.ker χ.toRingHom

omit [FiniteDimensional ℂ A] [TopologicalSpace A] [IsModuleTopology ℂ A] in
private theorem scalarExp_scalar (χ : A →ₐ[ℂ] ℂ) {b : ℕ} (hb : 0 < b)
    (z : ℂ) (v : scalarKernel χ) : χ (z • UnitLog.exp b (v : A)) = z := by
  have hmem := UnitLog.exp_sub_one_mem (scalarKernel χ) hb v.property
  have h : χ (UnitLog.exp b (v : A)) - 1 = 0 := by
    change χ (UnitLog.exp b (v : A) - 1) = 0 at hmem
    simpa only [map_sub, map_one] using hmem
  rw [map_smul, sub_eq_zero.mp h, smul_eq_mul, mul_one]

/-- In a local factor the inverse coordinates are `(z,v) ↦ z exp(v)`. -/
private def localCoordinates (χ : A →ₐ[ℂ] ℂ) (b : ℕ) (hb : 0 < b)
    (hn : scalarKernel χ ^ b = ⊥) : Aˣ ≃ₜ* ℂˣ × Multiplicative (scalarKernel χ) := by
  letI : IsTopologicalRing A := IsModuleTopology.isTopologicalRing ℂ A
  let f₀ (p : ℂˣ × Multiplicative (scalarKernel χ)) : A :=
    (p.1 : ℂ) • UnitLog.exp b (p.2.toAdd : A)
  let f : (ℂˣ × Multiplicative (scalarKernel χ)) →* Aˣ :=
    { toFun := fun p => ((UnitLog.unitIff χ b hb hn (f₀ p)).2
        ((scalarExp_scalar χ hb _ _).trans_ne p.1.ne_zero)).unit
      map_one' := by
        apply Units.ext
        change f₀ 1 = 1
        have he : UnitLog.exp b (0 : A) = 1 := by
          unfold UnitLog.exp
          rw [← Finset.sum_range_add_sum_Ico _ (show 1 ≤ b from hb)]
          simp only [Finset.sum_range_one, Nat.factorial_zero, Nat.cast_one, div_one,
            pow_zero, one_smul, add_eq_left]
          exact Finset.sum_eq_zero fun j hj => by
            rw [zero_pow (by have := (Finset.mem_Ico.mp hj).1; omega), smul_zero]
        simpa [f₀] using he
      map_mul' := by
        intro p q
        apply Units.ext
        change f₀ (p * q) = f₀ p * f₀ q
        change ((p.1 : ℂ) * (q.1 : ℂ)) • UnitLog.exp b ((p.2.toAdd : A) + (q.2.toAdd : A)) = _
        rw [UnitLog.expAdd _ b hb hn _ p.2.toAdd.property _ q.2.toAdd.property]
        simp only [f₀, smul_mul_assoc, mul_smul_comm, ← mul_smul]
        rw [mul_comm (p.1 : ℂ)] }
  have hval (p : ℂˣ × Multiplicative (scalarKernel χ)) : (f p : A) = f₀ p := rfl
  let g₀ (u : Aˣ) : A := UnitLog.logOneAdd b ((χ (u : A))⁻¹ • (u : A) - 1)
  have hneq (u : Aˣ) : χ (u : A) ≠ 0 :=
    (UnitLog.unitIff χ b hb hn _).mp u.isUnit
  have hg (u : Aˣ) := UnitLog.coordinates χ b hb hn (u : A) (hneq u)
  let g (u : Aˣ) : ℂˣ × Multiplicative (scalarKernel χ) :=
    (Units.map χ.toMonoidHom u, Multiplicative.ofAdd ⟨g₀ u, (hg u).1⟩)
  have hg₂ : Function.RightInverse g f := by
    intro u
    apply Units.ext
    exact (hg u).2.1
  have hg₁ : Function.LeftInverse g f := by
    intro p
    have hu := (hg (f p)).2.2 (p.1 : ℂ) (p.2.toAdd : A) p.2.toAdd.property (hval p).symm
    exact Prod.ext (Units.ext hu.1.symm) (Subtype.ext hu.2.symm)
  let e : (ℂˣ × Multiplicative (scalarKernel χ)) ≃* Aˣ :=
    { f with invFun := g, left_inv := hg₁, right_inv := hg₂ }
  have hcont := UnitLog.continuousCoordinates χ b hb hn
  refine ContinuousMulEquiv.symm { e with continuous_toFun := ?_, continuous_invFun := ?_ }
  · apply continuous_units f
    change Continuous f₀
    exact hcont.2.comp ((Units.continuous_val.comp continuous_fst).prodMk
      (continuous_snd : Continuous fun p : ℂˣ × Multiplicative (scalarKernel χ) => p.2.toAdd))
  · change Continuous g
    refine (IsModuleTopology.continuous_of_linearMap χ.toLinearMap).units_map _ |>.prodMk ?_
    apply Continuous.subtype_mk
    exact continuous_snd.comp (hcont.1.comp_continuous Units.continuous_val hneq)

end Local

/-- Combine the local logarithmic radii and nilpotent directions into a real vector. -/
private theorem unitCoordinates (D : Type*) [CommRing D] [Algebra ℂ D] [FiniteDimensional ℂ D]
    [TopologicalSpace D] [IsModuleTopology ℂ D] (hD : 0 < Module.finrank ℂ D) :
    ∃ a s : ℕ, Nonempty (Dˣ ≃ₜ* Multiplicative (Fin a → ℝ) × NoiseSpec.Torus s) := by
  let : IsTopologicalRing D := IsModuleTopology.isTopologicalRing ℂ D
  obtain ⟨F⟩ := localFactors D hD
  let A (j : Fin F.count) := (F.factor j).Carrier
  let χ (j : Fin F.count) : A j →ₐ[ℂ] ℂ := (F.factor j).scalar
  let I (j : Fin F.count) := scalarKernel (χ j)
  let (j : Fin F.count) : TopologicalSpace (A j) := moduleTopology ℂ (A j)
  let (j : Fin F.count) : IsModuleTopology ℂ (A j) := ⟨rfl⟩
  let (j : Fin F.count) : FiniteDimensional ℂ (A j) :=
    FiniteDimensional.of_surjective (F.project j).toLinearMap (by
      intro x
      classical
      exact ⟨F.embed j x, by simp [LocalFactorDecomposition.embed,
        LocalFactorDecomposition.project]⟩)
  let (j : Fin F.count) : IsTopologicalRing (A j) := IsModuleTopology.isTopologicalRing ℂ _
  let (j : Fin F.count) : T2Space (A j) := by
    let E := (Module.finBasis ℂ (A j)).equivFun
    let homeo : A j ≃ₜ (Fin (Module.finrank ℂ (A j)) → ℂ) :=
      { E with
        continuous_toFun := IsModuleTopology.continuous_of_linearMap E.toLinearMap
        continuous_invFun := IsModuleTopology.continuous_of_linearMap E.symm.toLinearMap }
    exact homeo.isEmbedding.t2Space
  let (j : Fin F.count) : ContinuousSMul ℝ (A j) := ⟨by
    exact (Complex.continuous_ofReal.comp continuous_fst).smul continuous_snd⟩
  let (j : Fin F.count) : FiniteDimensional ℝ (A j) := FiniteDimensional.trans ℝ ℂ _
  let e₀ : D ≃ₜ* (∀ j, A j) :=
    { F.equiv.toMulEquiv with
      continuous_toFun := IsModuleTopology.continuous_of_linearMap F.equiv.toLinearMap
      continuous_invFun := IsModuleTopology.continuous_of_linearMap F.equiv.symm.toLinearMap }
  let localE (j : Fin F.count) :
      (A j)ˣ ≃ₜ* (Multiplicative ℝ × Circle) × Multiplicative (I j) :=
    (localCoordinates (χ j) F.exponent F.exponent_pos (by
      change RingHom.ker (F.factor j).scalar.toRingHom ^ F.exponent = ⊥
      rw [← (F.factor j).ideal_eq_ker]
      exact F.ideal_pow_eq_bot j)).trans
    { MulEquiv.prodCongr polarCoordinates.toMulEquiv (MulEquiv.refl _) with
      continuous_toFun := (polarCoordinates.continuous.comp continuous_fst).prodMk continuous_snd
      continuous_invFun := (polarCoordinates.symm.continuous.comp continuous_fst).prodMk continuous_snd }
  let e₁ : (∀ j, (A j)ˣ) ≃ₜ* (∀ j, (Multiplicative ℝ × Circle) × Multiplicative (I j)) :=
    { MulEquiv.piCongrRight (fun j => (localE j).toMulEquiv) with
      continuous_toFun := continuous_pi fun j => (localE j).continuous.comp (continuous_apply j)
      continuous_invFun := continuous_pi fun j => (localE j).symm.continuous.comp (continuous_apply j) }
  let (j : Fin F.count) : ContinuousSMul ℝ (I j) := ⟨by
    apply Continuous.subtype_mk
    exact continuous_fst.smul (continuous_subtype_val.comp continuous_snd)⟩
  let V := (Fin F.count → ℝ) × (∀ j, I j)
  let e₂ : (∀ j, (Multiplicative ℝ × Circle) × Multiplicative (I j)) ≃ₜ*
        Multiplicative V × NoiseSpec.Torus F.count :=
    { toFun := fun p => (Multiplicative.ofAdd (fun j => (p j).1.1.toAdd,
        fun j => (p j).2.toAdd), fun j => (p j).1.2)
      invFun := fun p j => ((Multiplicative.ofAdd (p.1.toAdd.1 j), p.2 j),
        Multiplicative.ofAdd (p.1.toAdd.2 j))
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_mul' := fun _ _ => rfl
      continuous_toFun := ((continuous_pi fun j => continuous_fst.comp
        (continuous_fst.comp (continuous_apply j))).prodMk
        (continuous_pi fun j => continuous_snd.comp (continuous_apply j))).prodMk
        (continuous_pi fun j => continuous_snd.comp (continuous_fst.comp (continuous_apply j)))
      continuous_invFun := continuous_pi fun j =>
        (((continuous_apply j).comp (continuous_fst.comp continuous_fst)).prodMk
        ((continuous_apply j).comp continuous_snd)).prodMk
        ((continuous_apply j).comp (continuous_snd.comp continuous_fst)) }
  let B := (Module.finBasis ℝ V).equivFun
  let e₃ : Multiplicative V × NoiseSpec.Torus F.count ≃ₜ*
      Multiplicative (Fin (Module.finrank ℝ V) → ℝ) × NoiseSpec.Torus F.count :=
    { toFun := fun p => (Multiplicative.ofAdd (B p.1.toAdd), p.2)
      invFun := fun p => (Multiplicative.ofAdd (B.symm p.1.toAdd), p.2)
      left_inv := fun p => Prod.ext (B.symm_apply_apply p.1.toAdd) rfl
      right_inv := fun p => Prod.ext (B.apply_symm_apply p.1.toAdd) rfl
      map_mul' := fun p q => Prod.ext (B.map_add p.1.toAdd q.1.toAdd) rfl
      continuous_toFun := (B.toLinearMap.continuous_of_finiteDimensional.comp continuous_fst).prodMk
        continuous_snd
      continuous_invFun := (B.symm.toLinearMap.continuous_of_finiteDimensional.comp continuous_fst).prodMk
        continuous_snd }
  exact ⟨_, _, ⟨(Units.mapContinuousMulEquiv e₀).trans
    (ContinuousMulEquiv.piUnits.trans (e₁.trans (e₂.trans e₃)))⟩⟩

private theorem compact_real_projection {G : Type*} [Group G] [TopologicalSpace G]
    {a : ℕ} (f : G →* Multiplicative (Fin a → ℝ)) (hf : Continuous f)
    (K : Subgroup G) (hK : IsCompact (K : Set G)) {x : G} (hx : x ∈ K) :
    f x = 1 := by
  funext i
  let r (g : G) : ℝ := (f g).toAdd i
  have hr : Continuous r := (continuous_apply i).comp hf
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp (hK.image hr).isBounded
  change r x = 0
  by_contra hne
  have hp : 0 < |r x| := abs_pos.mpr hne
  obtain ⟨n, hn⟩ := exists_nat_gt (C / |r x|)
  have hnorm := hC (r (x ^ n)) ⟨x ^ n, K.pow_mem hx n, rfl⟩
  have hpow : r (x ^ n) = (n : ℝ) * r x := by
    change (f (x ^ n)).toAdd i = _
    rw [map_pow]
    change (n • (f x).toAdd) i = _
    rw [Pi.smul_apply, nsmul_eq_mul]
  rw [hpow, Real.norm_eq_abs, abs_mul, abs_of_nonneg (Nat.cast_nonneg n)] at hnorm
  exact (not_lt_of_ge hnorm) ((div_lt_iff₀ hp).mp hn)

/-- Product of the usual angle-to-circle maps. -/
private def angularCoordinates (a b : ℕ) :
    Multiplicative (GStar a b) ≃ₜ* Multiplicative (Fin a → ℝ) × NoiseSpec.Torus b :=
  { toFun := fun x => (Multiplicative.ofAdd x.toAdd.1,
      fun i => AddCircle.homeomorphCircle' (x.toAdd.2 i))
    invFun := fun x => Multiplicative.ofAdd (x.1.toAdd,
      fun i => AddCircle.homeomorphCircle'.symm (x.2 i))
    left_inv := fun x => Prod.ext rfl (funext fun i =>
      AddCircle.homeomorphCircle'.symm_apply_apply (x.toAdd.2 i))
    right_inv := fun x => Prod.ext rfl (funext fun i =>
      AddCircle.homeomorphCircle'.apply_symm_apply (x.2 i))
    map_mul' := fun x y => Prod.ext rfl (funext fun i => by
      change Real.Angle.toCircle (x.toAdd.2 i + y.toAdd.2 i) =
        Real.Angle.toCircle (x.toAdd.2 i) * Real.Angle.toCircle (y.toAdd.2 i)
      exact Real.Angle.toCircle_add _ _)
    continuous_toFun := continuous_fst.prodMk (continuous_pi fun i =>
      AddCircle.homeomorphCircle'.continuous.comp ((continuous_apply i).comp continuous_snd))
    continuous_invFun := continuous_fst.prodMk (continuous_pi fun i =>
      AddCircle.homeomorphCircle'.symm.continuous.comp ((continuous_apply i).comp continuous_snd)) }

private theorem compactQuotient {G : Type*} [CommGroup G] [TopologicalSpace G]
    {a s : ℕ} (U : G ≃ₜ* Multiplicative (Fin a → ℝ) × NoiseSpec.Torus s)
    (K : Subgroup G) (hK : IsCompact (K : Set G)) :
    letI : MeasurableSpace G := borel G
    ∃ (b : ℕ) (e : G ⧸ K ≃ₜ* Multiplicative (GStar a b))
      (σ : GStar a b → G), Measurable σ ∧
      ∀ x, e (QuotientGroup.mk (σ x)) = Multiplicative.ofAdd x := by
  let : MeasurableSpace G := borel G
  let : BorelSpace G := ⟨rfl⟩
  let R := Multiplicative (Fin a → ℝ)
  let T := NoiseSpec.Torus s
  let first : G →* R := (MonoidHom.fst R T).comp U.toMonoidHom
  let phase : G →* T := (MonoidHom.snd R T).comp U.toMonoidHom
  have hfirst : Continuous first := continuous_fst.comp U.continuous
  have hphase : Continuous phase := continuous_snd.comp U.continuous
  have hreal {x : G} (hx : x ∈ K) : first x = 1 :=
    compact_real_projection first hfirst K hK hx
  let H : Subgroup T := K.map phase
  have hH : IsClosed (H : Set T) := (hK.image hphase).isClosed
  obtain ⟨b, basis, E, η, hE, hηm, hη⟩ := TorusSubgroups.quotientTorus H hH
  let torusMap := torusProjection basis
  let Q : (R × T) →* (R × NoiseSpec.Torus b) :=
    { toFun := Prod.map id torusMap
      map_one' := Prod.ext rfl (map_one torusMap)
      map_mul' := fun x y => Prod.ext rfl (map_mul torusMap x.2 y.2) }
  let P := Q.comp U.toMonoidHom
  have ht : (torusMap : T → NoiseSpec.Torus b) = E ∘ QuotientGroup.mk :=
    funext fun z => (hE z).symm
  have hPc : Continuous P := by
    change Continuous (Prod.map id torusMap ∘ U)
    rw [ht]
    exact (continuous_id.prodMap (E.continuous.comp QuotientGroup.continuous_mk)).comp U.continuous
  have hPo : IsOpenMap P := by
    change IsOpenMap (Prod.map id torusMap ∘ U)
    rw [ht]
    have hi : IsOpenMap (id : R → R) := fun S hS => by simpa using hS
    exact (hi.prodMap (E.toHomeomorph.isOpenMap.comp QuotientGroup.isOpenMap_coe)).comp
      U.toHomeomorph.isOpenMap
  have hPs : Function.Surjective P := by
    intro y
    refine ⟨U.symm (y.1, η y.2), ?_⟩
    change Q (U (U.symm (y.1, η y.2))) = y
    rw [U.apply_symm_apply]
    exact Prod.ext rfl (hη y.2)
  have htor (z : T) : torusMap z = 1 ↔ z ∈ H := by
    rw [← hE z, ← map_one E, E.injective.eq_iff]
    exact QuotientGroup.eq_one_iff z
  have hker : P.ker = K := by
    ext x
    change P x = 1 ↔ x ∈ K
    constructor
    · intro hx
      obtain ⟨y, hy, hxy⟩ := Subgroup.mem_map.mp
        ((htor (phase x)).mp (congrArg Prod.snd hx))
      have heq : U y = U x := Prod.ext ((hreal hy).trans (congrArg Prod.fst hx).symm) hxy
      rwa [← U.injective heq]
    · intro hx
      exact Prod.ext (hreal hx) ((htor (phase x)).mpr (Subgroup.mem_map_of_mem _ hx))
  let p := (QuotientGroup.quotientMulEquivOfEq hker.symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective P hPs)
  have hp (x : G) : p (QuotientGroup.mk x) = P x := by
    change QuotientGroup.quotientKerEquivOfSurjective P hPs
      (QuotientGroup.quotientMulEquivOfEq hker.symm (QuotientGroup.mk x)) = _
    rw [QuotientGroup.quotientMulEquivOfEq_mk]
    rfl
  have hpc : Continuous p := (QuotientGroup.isQuotientMap_mk K).continuous_iff.mpr
    (by simpa only [Function.comp_def, hp] using hPc)
  have hpinv : Continuous p.symm := by
    apply (hPo.isQuotientMap hPc hPs).continuous_iff.mpr
    convert (QuotientGroup.continuous_mk : Continuous (QuotientGroup.mk : G → G ⧸ K)) using 1
    funext x
    exact p.symm_apply_eq.mpr (hp x).symm
  let pTop : G ⧸ K ≃ₜ* (R × NoiseSpec.Torus b) :=
    { p with continuous_toFun := hpc, continuous_invFun := hpinv }
  let e := pTop.trans (angularCoordinates a b).symm
  let σ (x : GStar a b) := U.symm (Multiplicative.ofAdd x.1,
    η (fun i => AddCircle.homeomorphCircle' (x.2 i)))
  refine ⟨b, e, σ, ?_, ?_⟩
  · have hm : Measurable (fun y : (Fin a → ℝ) × T =>
        U.symm (Multiplicative.ofAdd y.1, y.2)) := by
      exact Continuous.measurable (show Continuous _ from U.symm.continuous)
    exact hm.comp (measurable_fst.prodMk
      (hηm.comp (Measurable.of_eval fun i =>
        AddCircle.homeomorphCircle'.continuous.measurable.comp
          ((measurable_pi_apply i).comp measurable_snd))))
  · intro x
    apply (angularCoordinates a b).injective
    change (angularCoordinates a b) ((angularCoordinates a b).symm
      (p (QuotientGroup.mk (σ x)))) = _
    rw [ContinuousMulEquiv.apply_symm_apply, hp]
    change Q (U (U.symm _)) = _
    rw [ContinuousMulEquiv.apply_symm_apply]
    exact Prod.ext rfl (hη _)

theorem quotientCoordinates : OrbitCoordinatesSpec.quotientCoordinates := by
  intro D _ _ _ _ _ hD K hK
  obtain ⟨a, s, ⟨U⟩⟩ := unitCoordinates D hD
  obtain ⟨b, e, σ, hσ, hs⟩ := compactQuotient U K hK
  exact ⟨a, b, e, σ, hσ, fun x => congrArg Multiplicative.toAdd (hs x)⟩

end
end ArithmeticShiftLaws.OrbitCoordinates
