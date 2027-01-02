import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.AN10.D02.Amenable
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.AN10.D02.Reiter
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.AN10.D02.Full
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.Support.RotationPresentation
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Unitary
import Mathlib.Algebra.Star.UnitaryStarAlgAut

noncomputable section
namespace IndexGeometry.AN10.Rotation
open MeasureTheory Covariance.Spec FullNorm.Spec Spec
open scoped CStarAlgebra
universe u v
local instance {X : Type*} [TopologicalSpace X] : MeasurableSpace X := borel X
local instance {X : Type*} [TopologicalSpace X] : BorelSpace X := ⟨rfl⟩
set_option maxHeartbeats 800000
variable {α : System A G} {h : Haar.Spec.LeftHaar counting}
    {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
local notation "Op" => H →L[ℂ] H

theorem countHaar : Haar.Spec.LeftHaar counting := by
  unfold counting
  let : IsFiniteMeasureOnCompacts (Measure.count : Measure G) :=
    ⟨fun _ hs => Measure.count_apply_lt_top.mpr hs.finite_of_discrete⟩
  refine ⟨Measure.count_ne_zero'', (D11.Ch18.isRadon_iff_regular _).mpr inferInstance, ?_⟩
  intro a E hE
  rw [Measure.count_apply (isOpen_discrete _).measurableSet, Measure.count_apply hE,
      (mul_right_injective a).encard_image]

theorem actionExists (r : Circle) : ∃ α : System A G, Rotates r α := by
  let rot (s : Circle) : A →⋆ₐ[ℂ] A :=
    ContinuousMap.compStarAlgHom' ℂ ℂ (⟨fun z => s * z, by fun_prop⟩ : C(Circle,Circle))
  let e (s : Circle) : A ≃⋆ₐ[ℂ] A :=
    StarAlgEquiv.ofStarAlgHom (rot s) (rot s⁻¹)
      (by ext f z; change f (s * (s⁻¹ * z)) = f z; simp)
      (by ext f z; change f (s⁻¹ * (s * z)) = f z; simp)
  let m : Circle →* (A ≃⋆ₐ[ℂ] A) :=
    { toFun := e
      map_one' := by ext f z; change f (1 * z) = f z; simp
      map_mul' := by
        intro s t
        ext f z
        change f (s * t * z) = f (t * (s * z))
        rw [mul_comm s t, mul_assoc] }
  exact ⟨⟨m.comp (zpowersHom Circle r), fun _ => continuous_of_discreteTopology⟩,
    fun _ _ _ => rfl⟩

private lemma repOne {C : Type*} [CStarAlgebra C] (ρ : Star.Spec.Representation C H)
    (hd : Star.Spec.Nondegenerate C H ρ) : ρ 1 = 1 := by
  ext x
  refine (closure_minimal ?_ (isClosed_eq (ρ 1).continuous (1 : Op).continuous)) (hd x)
  apply (Submodule.span_le (p := LinearMap.eqLocus (ρ 1).toLinearMap (1 : Op).toLinearMap)).mpr
  rintro _ ⟨a,y,rfl⟩
  exact DFunLike.congr_fun ((map_mul ρ 1 a).symm.trans (by rw [one_mul])) y

@[simp] theorem single_apply (n : G) (a : A) (m : G) :
    single n a m = if m = n then a else 0 := rfl

private lemma atom {B : Type*} [NonUnitalCStarAlgebra B] {j : D →ₗ[ℂ] B}
    {p : CovariantPair α H} {R : Star.Spec.Representation B H}
    (hr : ∀ f x, R (j f) x = integrated counting h p f x) (n : G) (a : A) :
    R (j (single n a)) = p.val.1 a * (p.val.2.val n : Op) := by
  ext x
  rw [hr]
  unfold integrated counting
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := {n}) (by
    intro m hm
    simp [show m ≠ n from hm]), integral_singleton]
  simp [Measure.real]


variable {B : Type u} [CStarAlgebra B] {C : Type v} [CStarAlgebra C]

private lemma unitalize (ρ : B →⋆ₙₐ[ℂ] C) (hρ : ρ 1 = 1) :
    ∃ φ : B →⋆ₐ[ℂ] C, ∀ b, φ b = ρ b := by
  refine ⟨{ toFun := ρ
            map_add' := map_add ρ
            map_mul' := map_mul ρ
            map_zero' := map_zero ρ
            map_one' := hρ
            commutes' := fun c => by rw [Algebra.algebraMap_eq_smul_one, map_smul, hρ,
              Algebra.algebraMap_eq_smul_one]
            map_star' := map_star ρ }, fun _ => rfl⟩

private lemma pull {E : Type*} [CStarAlgebra E] (ρ : C →⋆ₐ[ℂ] E)
    (hi : Function.Injective ρ) (R : B →⋆ₐ[ℂ] E) (f : B → C)
    (hf : ∀ b, ρ (f b) = R b) :
    ∃ φ : B →⋆ₐ[ℂ] C, ∀ b, φ b = f b := by
  refine ⟨{ toFun := f
            map_add' := fun x y => hi (by simp [hf])
            map_mul' := fun x y => hi (by simp [hf])
            map_zero' := hi (by simp [hf])
            map_one' := hi (by simp [hf])
            commutes' := fun c => hi (by simp [hf, Algebra.algebraMap_eq_smul_one])
            map_star' := fun x => hi (by rw [hf, map_star, map_star, hf]) }, fun _ => rfl⟩

private lemma circleExt (φ ψ : A →⋆ₐ[ℂ] C) (he : φ coord = ψ coord) : φ = ψ := by
  exact ContinuousMap.UniqueHom.eq_of_continuous_of_map_id (Metric.sphere (0 : ℂ) 1)
    φ ψ (by fun_prop) (by fun_prop) he

private lemma calculus {z : C} (hz : z ∈ unitary C) :
    ∃ φ : A →⋆ₐ[ℂ] C, φ coord = z := by
  let k : C(spectrum ℂ z, Circle) :=
    ⟨fun x => ⟨x.val, mem_sphere_zero_iff_norm.mpr
      (spectrum.norm_eq_one_of_unitary hz x.property)⟩, by fun_prop⟩
  have hn := isStarNormal_of_mem_unitary hz
  exact ⟨(cfcHom (R := ℂ) hn).comp (ContinuousMap.compStarAlgHom' ℂ ℂ k), cfcHom_id hn⟩

private lemma coordUnitary : coord ∈ unitary A := by
  apply Unitary.mem_iff_star_mul_self.mpr
  ext z
  change star (z : ℂ) * z = 1
  rw [Complex.star_def, ← Circle.coe_inv_eq_conj, ← Circle.coe_mul, inv_mul_cancel, Circle.coe_one]

private lemma rotated {r : Circle} (ha : Rotates r α) :
    α.val gen coord = (r : ℂ) • coord := by
  ext z
  rw [ha]
  change ((r ^ (1 : ℤ) * z : Circle) : ℂ) = (r : ℂ) * z
  simp

theorem finiteSum (f : D) : ∃ s : Finset G, f = ∑ n ∈ s, single n (f n) := by
  classical
  have hf := f.hasCompactSupport.finite_of_discrete
  refine ⟨hf.toFinset, ?_⟩
  ext m z
  rw [CompactlySupportedContinuousMap.sum_apply, Finset.sum_eq_single m]
  · simp
  · intro n _ hn
    simp [Ne.symm hn]
  · intro hm
    have he : f m = 0 := by
      by_contra hne
      exact hm (hf.mem_toFinset.mpr (subset_tsupport f hne))
    simp [he]

private lemma conjugation {r : Circle} (ha : Rotates r α)
    (φ : A →⋆ₐ[ℂ] C) (V : G →* unitary C)
    (he : (V gen : C) * φ coord = (r : ℂ) • (φ coord * (V gen : C))) :
    ∀ n a, (V n : C) * φ a * star (V n : C) = φ (α.val n a) := by
  let β := (Unitary.conjStarAlgAut ℂ C).comp V
  let S : Subgroup G :=
    { carrier := {n | ∀ a, β n (φ a) = φ (α.val n a)}
      one_mem' := by intro a; simp
      mul_mem' := by
        intro m n hm hn a
        rw [map_mul, map_mul]
        change β m (β n (φ a)) = φ (α.val m (α.val n a))
        rw [hn a, hm]
      inv_mem' := by
        intro m hm a
        apply (β m).injective
        change β m (β m⁻¹ (φ a)) = β m (φ (α.val m⁻¹ a))
        rw [hm, ← StarAlgEquiv.mul_apply, ← StarAlgEquiv.mul_apply, ← map_mul, ← map_mul]
        simp }
  have hs : gen ∈ S := by
    have hh : (β gen).toStarAlgHom.comp φ = φ.comp (α.val gen).toStarAlgHom := by
      apply circleExt
      change (V gen : C) * φ coord * star (V gen : C) = φ (α.val gen coord)
      rw [he, smul_mul_assoc, mul_assoc, (V gen).property.2, mul_one, rotated ha, map_smul]
    exact fun a => DFunLike.congr_fun hh a
  intro n
  have hn : n ∈ S := by
    have e : gen ^ n.toAdd = n := by
      apply Multiplicative.toAdd.injective
      simp [gen]
    exact e ▸ S.zpow_mem hs n.toAdd
  exact hn

private lemma makePair (φ : A →⋆ₐ[ℂ] (Op)) (V : G →* unitary (Op))
    (hc : ∀ n a, (V n : Op) * φ a * star (V n : Op) = φ (α.val n a)) :
    ∃ p : CovariantPair α H, (∀ a, p.val.1 a = φ a) ∧
      ∀ n, (p.val.2.val n : Op) = (V n : Op) := by
  let W : Haar.Spec.Representation G H :=
    ⟨Unitary.linearIsometryEquiv.toMonoidHom.comp V, fun _ => continuous_of_discreteTopology⟩
  refine ⟨⟨(φ.toNonUnitalStarAlgHom, W), ?_, ?_⟩, fun _ => rfl, fun _ => rfl⟩
  · intro x
    apply subset_closure
    apply Submodule.subset_span
    exact ⟨1,x, show φ 1 x = x by rw [map_one]; rfl⟩
  · intro n a x
    exact DFunLike.congr_fun (hc n a) x

private lemma unitaryOp (e : H ≃ₗᵢ[ℂ] H) : (e : Op) ∈ unitary (Op) := by
  rw [Unitary.mem_iff]
  change ContinuousLinearMap.adjoint (e : Op) * _ = _ ∧
    _ * ContinuousLinearMap.adjoint (e : Op) = _
  rw [e.adjoint_eq_symm]
  exact ⟨ContinuousLinearMap.ext e.symm_apply_apply, ContinuousLinearMap.ext e.apply_symm_apply⟩

private lemma extend {j : D →ₗ[ℂ] B} (hj : IsFull α counting h j)
    (φ : A →⋆ₐ[ℂ] C) (V : G →* unitary C)
    (hc : ∀ n a, (V n : C) * φ a * star (V n : C) = φ (α.val n a)) :
    ∃ ψ : B →⋆ₐ[ℂ] C, ∀ n a, ψ (j (single n a)) = φ a * (V n : C) := by
  obtain ⟨K,κ,ι,c,π,ξ,L,_,_,hi,hd⟩ := C03.Faithful.faithfulSum C
  obtain ⟨ρ,hρ⟩ := unitalize L (repOne L hd)
  have his : Isometry ρ := (funext hρ).symm ▸ hi
  let W := (Unitary.map (StarMonoidHom.ofClass ρ)).toMonoidHom.comp V
  have hw (n : G) : (W n : lp K 2 →L[ℂ] lp K 2) = ρ (V n) := rfl
  obtain ⟨p,hp,hu⟩ := makePair (α := α) (ρ.comp φ) W (by
    intro n a
    rw [hw, StarAlgHom.comp_apply, StarAlgHom.comp_apply,
        ← map_star, ← map_mul, ← map_mul, hc])
  obtain ⟨R,⟨hr,he,_⟩,_⟩ := FullNorm.extension counting h j hj p
  obtain ⟨T,hT⟩ := unitalize R (repOne R hr)
  have ht (n : G) (a : A) : T (j (single n a)) = ρ (φ a * (V n : C)) := by
    rw [hT, atom he, hp, hu, hw, map_mul]
    rfl
  have hall (b : B) : ∃ x, ρ x = T b := by
    refine hj.2.1.induction_on b (p := fun b => T b ∈ Set.range ρ)
      (his.isClosedEmbedding.isClosed_range.preimage (by fun_prop : Continuous T)) ?_
    intro f
    obtain ⟨s,hs⟩ := finiteSum f
    refine ⟨∑ n ∈ s, φ (f n) * (V n : C), ?_⟩
    conv => rhs; rw [hs]
    simp only [map_sum, ht]
  choose f hf using hall
  obtain ⟨ψ,hψ⟩ := pull ρ his.injective T f hf
  exact ⟨ψ, fun n a => his.injective (by rw [hψ, hf, ht])⟩

private lemma fullUnit {E : Type*} [NonUnitalCStarAlgebra E] {j : D →ₗ[ℂ] E}
    (hj : IsFull α counting h j) : IsUnital E := by
  obtain ⟨K,κ,ι,c,R,p,hi,_,hr,_⟩ := (D02.Full.universal.{0,0,0,_}.2.2 counting h j hj).2
  have h1 : R (j (single 1 1)) = 1 := by
    rw [atom hr.1, repOne _ p.property.1, one_mul, map_one]
    rfl
  exact ⟨j (single 1 1), fun x =>
    ⟨hi.injective (by rw [map_mul, h1, one_mul]), hi.injective (by rw [map_mul, h1, mul_one])⟩⟩

theorem existsFull (α : System A G) (h : Haar.Spec.LeftHaar counting) :
    ∃ (B : Type 1) (_ : CStarAlgebra B) (j : D →ₗ[ℂ] B), IsFull α counting h j := by
  obtain ⟨B,b,j,hj⟩ := FullNorm.construction α counting h
  let hu := fullUnit hj
  exact ⟨B, IsUnital.toCStarAlgebra, j, hj⟩

theorem generators {r : Circle} (ha : Rotates r α) {j : D →ₗ[ℂ] B}
    (hj : IsFull α counting h j) :
    ∃ (i : A →⋆ₐ[ℂ] B) (V : G →* unitary B),
      (∀ n a, j (single n a) = i a * (V n : B)) ∧
      (V gen : B) * i coord = (r : ℂ) • (i coord * (V gen : B)) := by
  obtain ⟨K,κ,ι,c,R,p,hi,hd,hr,_⟩ := (D02.Full.universal.{0,0,0,u}.2.2 counting h j hj).2
  obtain ⟨ρ,hρ⟩ := unitalize R (repOne _ hd)
  have hin : Function.Injective ρ := by
    intro x y he
    apply hi.injective
    rwa [← hρ, ← hρ]
  obtain ⟨π,hπ⟩ := unitalize p.val.1 (repOne _ p.property.1)
  have hi₀ (a : A) : ρ (j (single 1 a)) = π a := by
    rw [hρ, atom hr.1, hπ, map_one]
    exact mul_one _
  obtain ⟨i,hi'⟩ := pull ρ hin π (fun a => j (single 1 a)) hi₀
  have hiπ (a : A) : ρ (i a) = p.val.1 a := by rw [hi', hi₀, hπ]
  let v (n : G) := j (single n 1)
  have hv (n : G) : ρ (v n) = (p.val.2.val n : K →L[ℂ] K) := by
    unfold v
    rw [hρ, atom hr.1, repOne _ p.property.1, one_mul]
  have hu (n : G) : v n ∈ unitary B := by
    have hh := unitaryOp (p.val.2.val n)
    rw [Unitary.mem_iff] at hh ⊢
    exact ⟨hin (by rw [map_mul, map_star, hv, map_one, hh.1]),
      hin (by rw [map_mul, map_star, hv, map_one, hh.2])⟩
  let V : G →* unitary B :=
    { toFun := fun n => ⟨v n, hu n⟩
      map_one' := Subtype.ext (hin (show ρ (v 1) = ρ 1 by
        rw [hv, map_one, map_one]; rfl))
      map_mul' := fun n m => Subtype.ext (hin (show ρ (v (n*m)) = ρ (v n * v m) by
        rw [hv, map_mul ρ, hv, hv, map_mul]; rfl)) }
  refine ⟨i,V,fun n a => hin ?_,hin ?_⟩
  · change ρ _ = ρ (i a * v n)
    rw [map_mul, hiπ, hv, hρ, atom hr.1]
  · change ρ (v gen * i coord) = ρ ((r : ℂ) • (i coord * v gen))
    rw [map_smul, map_mul, map_mul, hv, hiπ, ← smul_mul_assoc, ← map_smul, ← rotated ha]
    ext x
    have he := p.property.2 gen coord (p.val.2.val gen x)
    rw [LinearIsometryEquiv.symm_apply_apply] at he
    exact he

private lemma unique {j : D →ₗ[ℂ] B} (hd : DenseRange j)
    (i : A →⋆ₐ[ℂ] B) (V : G →* unitary B)
    (hs : ∀ n a, j (single n a) = i a * (V n : B))
    (ψ χ : B →⋆ₐ[ℂ] C) (hz : ψ (i coord) = χ (i coord))
    (ht : ψ (V gen) = χ (V gen)) : ψ = χ := by
  have hi := circleExt (ψ.comp i) (χ.comp i) hz
  let W (φ : B →⋆ₐ[ℂ] C) := (Unitary.map (StarMonoidHom.ofClass φ)).toMonoidHom.comp V
  have hw : W ψ = W χ := (zpowersHom (unitary C)).symm.injective (Subtype.ext ht)
  have he (n : G) : ψ (V n) = χ (V n) :=
    congrArg Subtype.val (DFunLike.congr_fun hw n)
  ext b
  refine hd.induction_on b (isClosed_eq (by fun_prop : Continuous ψ)
    (by fun_prop : Continuous χ)) ?_
  intro f
  obtain ⟨s,hf⟩ := finiteSum f
  rw [hf, map_sum, map_sum, map_sum]
  apply Finset.sum_congr rfl
  intro n _
  rw [hs, map_mul, map_mul, he, show ψ (i (f n)) = χ (i (f n)) from DFunLike.congr_fun hi _]

theorem presentation : Spec.presentation.{u,v} := by
  intro θ _
  constructor
  · obtain ⟨α,ha⟩ := actionExists (phase θ)
    exact ⟨α,countHaar,ha,existsFull α countHaar⟩
  intro α h ha B _ j hj
  obtain ⟨i,V,hs,hr⟩ := generators ha hj
  have hZ : j (single 1 coord) = i coord := by rw [hs, map_one]; exact mul_one _
  have hU : j (single gen 1) = (V gen : B) := by rw [hs, map_one, one_mul]
  dsimp only
  rw [hZ, hU]
  refine ⟨?_, ?_, (V gen).property, hr, ?_, ?_⟩
  · rw [hs, map_one, map_one, one_mul]; rfl
  · exact (Unitary.map (StarMonoidHom.ofClass i) ⟨coord,coordUnitary⟩).property
  · intro C _ z t hz ht he
    obtain ⟨φ,hφ⟩ := calculus hz
    let W := zpowersHom (unitary C) ⟨t,ht⟩
    have hw : (W gen : C) = t := by simp [W,gen]
    obtain ⟨ψ,hψ⟩ := extend hj φ W (conjugation ha φ W (by rw [hw,hφ,he]))
    have hz' : ψ (i coord) = z := by
      rw [← hZ, hψ, hφ, map_one]; exact mul_one _
    have ht' : ψ (V gen) = t := by rw [← hU, hψ, map_one, one_mul, hw]
    exact ⟨ψ,⟨hz',ht'⟩, fun χ hχ => unique hj.2.1 i V hs χ ψ
      (hχ.1.trans hz'.symm) (hχ.2.trans ht'.symm)⟩
  · obtain ⟨H,n,k,c,R,p,_,_,_,hp⟩ := (D02.Full.universal.{0,0,0,u}.2.2 counting h j hj).2
    obtain ⟨C,b,l,_,_,_,_,hl,q,hq,he⟩ :=
      D02.Reduced.quotient α counting h p.val.1 p.property.1 hp j hj
    have hn : ∀ f T, RegularComparison.Spec.Regular α counting h p.val.1 f T →
        ‖q (j f)‖ = ‖T‖ := fun f T ht => by rw [he, (hl f).2 T ht]
    exact ⟨H,n,k,c,p.val.1,p.property.1,hp,C,b,q,hq,
      D02.Amenable.isometric α counting h (D02.reiter.2 G) p.val.1 p.property.1 hp j hj q hn,
      fun f => ⟨(hl f).1, hn f⟩⟩

end IndexGeometry.AN10.Rotation
