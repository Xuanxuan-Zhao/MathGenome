import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C06.InvariantTensors
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C06.TensorFields
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C03.Isotropy
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Geometry.Manifold.Algebra.Structures

open Function Set Bundle FiberBundle
open scoped ContDiff Manifold Topology BigOperators

namespace GeoEleven

open Specs.GeoEleven.InvariantTensors

theorem evaluationCoordinateChange : evaluationCoordinateChangeType := by
  intro U V W _ _ _ _ _ _ r s e c T t
  constructor
  · rw [tensorTransport_trans]
    rfl
  · rw [tensorTransport_trans, ← LinearEquiv.trans_assoc, LinearEquiv.self_trans_symm,
      LinearEquiv.refl_trans]

private theorem transport_slots {V W : Type*} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup W] [Module ℝ W] {r s : ℕ} (e : V ≃ₗ[ℝ] W)
    (T : Tensor r s V) (α : Fin r → Module.Dual ℝ W) (v : Fin s → W) :
    tensorTransport e T (slotArguments α v) =
      T (slotArguments (fun i => e.dualMap (α i)) (fun i => e.symm (v i))) := by
  change T (fun i => _) = _
  congr 1
  funext i
  cases i <;> rfl

private theorem leftSymm {V W : Type*} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup W] [Module ℝ W] {r s : ℕ} (e : V ≃ₗ[ℝ] W) (T : Tensor r s V)
      (h : ∀ α v (σ : Equiv.Perm (Fin r)),
        T (slotArguments (α ∘ σ) v) = T (slotArguments α v)) :
      ∀ α v (σ : Equiv.Perm (Fin r)), tensorTransport e T (slotArguments (α ∘ σ) v) =
          tensorTransport e T (slotArguments α v) := by
  intro α v σ
  simp only [transport_slots]
  exact h (fun i => e.dualMap (α i)) (fun i => e.symm (v i)) σ
private theorem rightSymm {V W : Type*} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup W] [Module ℝ W] {r s : ℕ} (e : V ≃ₗ[ℝ] W) (T : Tensor r s V)
      (h : ∀ α v (σ : Equiv.Perm (Fin s)),
        T (slotArguments α (v ∘ σ)) = T (slotArguments α v)) :
      ∀ α v (σ : Equiv.Perm (Fin s)), tensorTransport e T (slotArguments α (v ∘ σ)) =
          tensorTransport e T (slotArguments α v) := by
  intro α v σ
  simp only [transport_slots]
  exact h (fun i => e.dualMap (α i)) (fun i => e.symm (v i)) σ
private theorem leftAlt {V W : Type*} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup W] [Module ℝ W] {r s : ℕ} (e : V ≃ₗ[ℝ] W) (T : Tensor r s V)
      (h : ∀ α v (i j : Fin r), i ≠ j → α i = α j → T (slotArguments α v) = 0) :
      ∀ α v (i j : Fin r), i ≠ j → α i = α j →
        tensorTransport e T (slotArguments α v) = 0 := by
  intro α v i j hij hα
  rw [transport_slots]
  exact h _ _ i j hij (congrArg e.dualMap hα)
private theorem rightAlt {V W : Type*} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup W] [Module ℝ W] {r s : ℕ} (e : V ≃ₗ[ℝ] W) (T : Tensor r s V)
      (h : ∀ α v (i j : Fin s), i ≠ j → v i = v j → T (slotArguments α v) = 0) :
      ∀ α v (i j : Fin s), i ≠ j → v i = v j →
        tensorTransport e T (slotArguments α v) = 0 := by
  intro α v i j hij hv
  rw [transport_slots]
  exact h _ _ i j hij (congrArg e.symm hv)

theorem tensorTransportSlotProperties : tensorTransportSlotPropertiesType := by
  intro V W _ _ _ _ r s e T
  have hback : tensorTransport e.symm (tensorTransport e T) = T := by
    rw [tensorTransport_trans, LinearEquiv.self_trans_symm, tensorTransport_refl]
  refine ⟨⟨?_, leftSymm e T⟩, ⟨?_, rightSymm e T⟩, ⟨?_, leftAlt e T⟩, ⟨?_, rightAlt e T⟩⟩
  all_goals intro h
  · exact hback ▸ leftSymm e.symm (tensorTransport e T) h
  · exact hback ▸ rightSymm e.symm (tensorTransport e T) h
  · exact hback ▸ leftAlt e.symm (tensorTransport e T) h
  · exact hback ▸ rightAlt e.symm (tensorTransport e T) h

section Quotient

variable {E G F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Group G]
  [TopologicalSpace G] [ChartedSpace E G] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {H : Subgroup G} [ChartedSpace F (G ⧸ H)]

local notation "I" => 𝓘(ℝ, E)
local notation "J" => 𝓘(ℝ, F)
local notation "Q" => (G ⧸ H)
local notation "qmk" => (QuotientGroup.mk : G → Q)
local notation "baseCoset" => (qmk 1)

variable (hs : ContMDiffSMul 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ G (G ⧸ H))

-- All the tangent fibers are modeled on F. The action itself still determines
-- their identification via its differential.
private noncomputable abbrev actionDerivative (g : G) (x : Q) : F ≃ₗ[ℝ] F :=
  cosetLeftDerivativeValue H hs g x

local notation "D" => (actionDerivative hs)

private theorem invariant_iff {r s : ℕ} (g : G) (T : TensorField r s F Q) :
    TensorFieldInvariantUnder (cosetLeftValue H hs g) T ↔
    ∀ x, tensorTransport (D g x) (T x) = T (g • x) :=
  @tensorFieldInvariantUnder_iff_transport r s F Q _ _ _ _ _ T

private theorem derivative_one (x : Q) : D 1 x = LinearEquiv.refl ℝ F := by
  ext v
  have he : (cosetLeftValue H hs 1 : Q → Q) = id := funext (one_smul G)
  change mfderiv J J (cosetLeftValue H hs 1) x v = v
  rw [he, mfderiv_id]
  rfl

private theorem derivative_mul (g k : G) (x : Q) :
    D (g * k) x = (D k x).trans (D g (k • x)) := by
  ext v
  have he : (cosetLeftValue H hs (g * k) : Q → Q) =
      cosetLeftValue H hs g ∘ cosetLeftValue H hs k := funext (mul_smul g k)
  change mfderiv J J (cosetLeftValue H hs (g * k)) x v =
    mfderiv J J (cosetLeftValue H hs g) (k • x)
      (mfderiv J J (cosetLeftValue H hs k) x v)
  rw [he, mfderiv_comp x ((cosetLeftValue H hs g).contMDiff.mdifferentiableAt (by simp))
    ((cosetLeftValue H hs k).contMDiff.mdifferentiableAt (by simp))]
  rfl

omit [TopologicalSpace G] in
private theorem coset_action_base (g : G) : g • baseCoset = qmk g := by
  change qmk (g * 1) = qmk g
  rw [mul_one]

omit [TopologicalSpace G] in
private theorem coset_subgroup_base (h : H) : (h : G) • baseCoset = baseCoset := by
  rw [coset_action_base]
  exact (QuotientGroup.eq (s := H)).2 (by simp [H.inv_mem h.prop])

private noncomputable def extendTensor {r s : ℕ} (u : Tensor r s F) :
    TensorField r s F Q :=
  fun x => tensorTransport (D (QuotientGroup.mk_surjective x).choose baseCoset) u

private theorem extendTensor_mk {r s : ℕ} {u : Tensor r s F}
    (hu : ∀ h : H, tensorTransport (D (h : G) baseCoset) u = u) (g : G) :
    extendTensor hs u (qmk g) = tensorTransport (D g baseCoset) u := by
  let k : G := (QuotientGroup.mk_surjective (qmk g)).choose
  have hk : qmk k = qmk g := (QuotientGroup.mk_surjective (qmk g)).choose_spec
  let h : H := ⟨g⁻¹ * k, (QuotientGroup.eq (s := H)).1 hk.symm⟩
  have hg : g * (h : G) = k := by simp [h]
  change tensorTransport (D k baseCoset) u = _
  rw [← hg, derivative_mul, coset_subgroup_base, ← tensorTransport_trans, hu]

private theorem invariant_extendTensor {r s : ℕ} {u : Tensor r s F}
    (hu : ∀ h : H, tensorTransport (D (h : G) baseCoset) u = u) (g : G) :
    TensorFieldInvariantUnder (cosetLeftValue H hs g) (extendTensor hs u) := by
  apply (invariant_iff hs g _).mpr
  intro x
  obtain ⟨k, rfl⟩ := QuotientGroup.mk_surjective x
  change tensorTransport (D g (qmk k)) (extendTensor hs u (qmk k)) = extendTensor hs u (qmk (g * k))
  rw [extendTensor_mk hs hu, extendTensor_mk hs hu, tensorTransport_trans, derivative_mul,
    coset_action_base]

private theorem smooth_tensor_slot_evaluation {r s : ℕ} (u : Tensor r s F)
    {U : Set Q} (q : Q → ∀ i : Fin r ⊕ Fin s, TensorSlot r s F i)
    (b : Module.Basis (Fin (Module.finrank ℝ F)) ℝ F)
    (hq : ∀ i j, ContMDiffOn J 𝓘(ℝ, ℝ) ∞
      (fun x => (Specs.GeoEleven.TensorFields.tensorSlotBasis b i).repr (q x i) j) U) :
    ContMDiffOn J 𝓘(ℝ, ℝ) ∞ (fun x => u (q x)) U := by
  classical
  let B := Specs.GeoEleven.TensorFields.tensorSlotBasis (r := r) (s := s) b
  refine (contMDiffOn_finsetSum (t := Finset.univ)
    (f := fun j : (Fin r ⊕ Fin s) → Fin (Module.finrank ℝ F) => fun x =>
      (∏ i, (B i).repr (q x i) (j i)) * u (fun i => B i (j i))) ?_).congr ?_
  · intro j _
    exact (contMDiffOn_finsetProd fun i _ => hq i (j i)).mul contMDiffOn_const
  · intro x _
    have he : q x = fun i => ∑ j, (B i).repr (q x i) j • B i j := by
      funext i
      exact ((B i).sum_repr (q x i)).symm
    conv_lhs => rw [he]
    rw [MultilinearMap.map_sum]
    simp only [MultilinearMap.map_smul_univ, smul_eq_mul]

private theorem smooth_tensor_evaluation [FiniteDimensional ℝ F] {r s : ℕ} (u : Tensor r s F) {U : Set Q}
    (α : Q → Fin r → Module.Dual ℝ F) (v : Q → Fin s → F)
    (hα : ∀ i w, ContMDiffOn J 𝓘(ℝ, ℝ) ∞ (fun x => α x i w) U)
    (hv : ∀ j, ContMDiffOn J 𝓘(ℝ, F) ∞ (fun x => v x j) U) :
    ContMDiffOn J 𝓘(ℝ, ℝ) ∞ (fun x => u (slotArguments (α x) (v x))) U := by
  let b := Module.finBasis ℝ F
  apply smooth_tensor_slot_evaluation u (fun x => slotArguments (α x) (v x)) b
  intro i j
  cases i with
  | inl i =>
    simp only [Specs.GeoEleven.TensorFields.tensorSlotBasis, slotArguments]
    refine (hα i (b j)).congr fun x _ => ?_
    exact @Module.Basis.dualBasis_repr ℝ F _ _ _ _ (fun a b => Classical.propDecidable (a = b))
      b _ (α x i) j
  | inr i =>
    simp only [Specs.GeoEleven.TensorFields.tensorSlotBasis, slotArguments]
    exact (b.coord j).toContinuousLinearMap.contMDiff.comp_contMDiffOn (hv i)

omit [TopologicalSpace G] in
private theorem inverse_smul_section {σ : Q → G} {U : Set Q}
    (hσ : ∀ x ∈ U, qmk (σ x) = x) {x : Q} (hx : x ∈ U) :
    (σ x)⁻¹ • x = baseCoset := by
  calc
    (σ x)⁻¹ • x = (σ x)⁻¹ • qmk (σ x) :=
      congrArg ((σ x)⁻¹ • ·) (hσ x hx).symm
    _ = baseCoset := congrArg qmk (inv_mul_cancel (σ x))

private theorem derivative_symm_section {σ : Q → G} {U : Set Q}
    (hσ : ∀ x ∈ U, qmk (σ x) = x) {x : Q} (hx : x ∈ U) :
    (D (σ x) baseCoset).symm = D (σ x)⁻¹ x := by
  have h := derivative_mul hs (σ x)⁻¹ (σ x) baseCoset
  rw [inv_mul_cancel, derivative_one, coset_action_base, hσ x hx] at h
  ext v
  have hv := LinearEquiv.congr_fun h ((D (σ x) baseCoset).symm v)
  simpa only [LinearEquiv.refl_apply, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply] using hv

variable [IsManifold 𝓘(ℝ, F) ∞ (G ⧸ H)]

variable [FiniteDimensional ℝ E] [T2Space G] [SecondCountableTopology G]
  [LieGroup 𝓘(ℝ, E) ∞ G] [FiniteDimensional ℝ F]
  [T2Space (G ⧸ H)] [SecondCountableTopology (G ⧸ H)]

set_option maxHeartbeats 900000 in
private theorem smooth_extendTensor {r s : ℕ} {u : Tensor r s F}
    (hp : SmoothSubmersion I J qmk)
    (hu : ∀ h : H, tensorTransport (D (h : G) baseCoset) u = u) :
    TensorFieldSmooth (extendTensor hs u) := by
  classical
  intro a q x hx
  obtain ⟨g, hg⟩ := QuotientGroup.mk_surjective x
  obtain ⟨V, σ, hV, hgV, hσ, _, hsec⟩ := cosetLocalSection H hp g
  let τ := trivializationAt F (TangentSpace J) a
  let τ₀ := trivializationAt F (TangentSpace J) baseCoset
  let U := V ∩ τ.baseSet
  have hUx : x ∈ U := ⟨hg ▸ hgV, hx⟩
  have hU : IsOpen U := hV.inter τ.open_baseSet
  have hsmooth : ContMDiffOn J I ∞ σ U := hσ.mono inter_subset_left
  have hsec' : ∀ y ∈ U, qmk (σ y) = y := fun y hy => hsec y hy.1
  have ho : baseCoset ∈ τ₀.baseSet := FiberBundle.mem_baseSet_trivializationAt F (TangentSpace J) baseCoset
  let lift (p : G × TangentBundle J Q) : TangentBundle J Q :=
    ⟨p.1 • p.2.proj, mfderiv J J (fun y : Q => p.1 • y) p.2.proj p.2.2⟩
  have hlift : ContMDiff ((I).prod (J).tangent) (J).tangent ∞ lift :=
    GeoEleven.contMDiff_tangentMapFamily (f := fun p : G × Q => p.1 • p.2) hs.contMDiff_smul
  have hforward (v : F) : ContMDiffOn J 𝓘(ℝ, F) ∞
      (fun y => τ.linearMapAt ℝ y (D (σ y) baseCoset v)) U := by
    let f (y : Q) := lift (σ y, (⟨baseCoset, v⟩ : TangentBundle J Q))
    have hf : ContMDiffOn J (J).tangent ∞ f U := hlift.comp_contMDiffOn
      (hsmooth.prodMk contMDiffOn_const)
    have hproj (y : Q) (hy : y ∈ U) : (f y).proj = y :=
      (coset_action_base (σ y)).trans (hsec' y hy)
    have hf' := (Bundle.Trivialization.contMDiffOn_iff
      (e := τ) (f := f) (s := U) (fun y hy => τ.mem_source.mpr ((hproj y hy).symm ▸ hy.2))).mp hf
    apply hf'.2.congr
    intro y hy
    have hEq : f y = (⟨y, D (σ y) baseCoset v⟩ : TangentBundle J Q) :=
      Bundle.TotalSpace.ext (hproj y hy) HEq.rfl
    rw [hEq]
    exact τ.continuousLinearMapAt_apply_of_mem ℝ hy.2 _
  have hbackward (v : F) : ContMDiffOn J 𝓘(ℝ, F) ∞
      (fun y => (D (σ y) baseCoset).symm (τ.symmₗ ℝ y v)) U := by
    let w (y : Q) : TangentBundle J Q := ⟨y, τ.symmₗ ℝ y v⟩
    have hw : ContMDiffOn J (J).tangent ∞ w U := by
      apply (τ.contMDiffOn_section_iff hU inter_subset_right).2
      apply (contMDiffOn_const (c := v)).congr
      intro y hy
      exact (τ.continuousLinearMapAt_apply_of_mem ℝ hy.2 _).symm.trans
        (τ.continuousLinearMapAt_symmL hy.2 v)
    let f (y : Q) := lift ((σ y)⁻¹, w y)
    have hf : ContMDiffOn J (J).tangent ∞ f U :=
      hlift.comp_contMDiffOn (hsmooth.inv.prodMk hw)
    have hproj (y : Q) (hy : y ∈ U) : (f y).proj = baseCoset :=
      inverse_smul_section hsec' hy
    have hf' := (Bundle.Trivialization.contMDiffOn_iff (e := τ₀) (f := f) (s := U)
      (fun y hy => τ₀.mem_source.mpr ((hproj y hy).symm ▸ ho))).mp hf
    let L : F →L[ℝ] F := τ₀.symmL ℝ baseCoset
    apply (L.contMDiff.comp_contMDiffOn hf'.2).congr
    intro y hy
    have hEq : f y = (⟨baseCoset, D (σ y)⁻¹ y (τ.symmₗ ℝ y v)⟩ : TangentBundle J Q) :=
      Bundle.TotalSpace.ext (hproj y hy) HEq.rfl
    change (D (σ y) baseCoset).symm (τ.symmₗ ℝ y v) = L (τ₀ (f y)).2
    have hcoeff := τ₀.continuousLinearMapAt_apply_of_mem ℝ ho
      (D (σ y)⁻¹ y (τ.symmₗ ℝ y v))
    calc
      _ = D (σ y)⁻¹ y (τ.symmₗ ℝ y v) :=
        LinearEquiv.congr_fun (derivative_symm_section hs hsec' hy) _
      _ = L (τ₀ ⟨baseCoset, D (σ y)⁻¹ y (τ.symmₗ ℝ y v)⟩).2 :=
        (τ₀.symmL_continuousLinearMapAt ho _).symm.trans (congrArg L hcoeff)
      _ = L (τ₀ (f y)).2 :=
        congrArg (fun z : TangentBundle J Q => L (τ₀ z).2) hEq.symm
  let α (y : Q) (i : Fin r) : Module.Dual ℝ F :=
    (τ.linearMapAt ℝ y).dualMap (q (.inl i)) ∘ₗ (D (σ y) baseCoset).toLinearMap
  let v (y : Q) (j : Fin s) : F :=
    (D (σ y) baseCoset).symm (τ.symmₗ ℝ y (q (.inr j)))
  have hα (i : Fin r) (w : F) : ContMDiffOn J 𝓘(ℝ, ℝ) ∞ (fun y => α y i w) U := by
    let L : F →L[ℝ] ℝ := (q (.inl i) : F →ₗ[ℝ] ℝ).toContinuousLinearMap
    exact L.contMDiff.comp_contMDiffOn (hforward w)
  have hv (j : Fin s) : ContMDiffOn J 𝓘(ℝ, F) ∞ (fun y => v y j) U :=
    hbackward (q (.inr j))
  have hargs := smooth_tensor_evaluation u α v hα hv
  have hout : ContMDiffOn J 𝓘(ℝ, ℝ) ∞
      (fun y => tensorInTangentChart (extendTensor hs u) a y q) U := by
    apply hargs.congr
    intro y hy
    let T (z : Q) : Tensor r s F := extendTensor hs u z
    have ht : extendTensor hs u y = tensorTransport (D (σ y) baseCoset) u := by
      change T y = _
      exact (congrArg T (hsec' y hy).symm).trans (extendTensor_mk hs hu (σ y))
    change ((extendTensor hs u y).compLinearMap _) q = u (slotArguments (α y) (v y))
    rw [ht]
    change u _ = u _
    congr 1
    funext i
    cases i <;> rfl
  exact ((hout x hUx).contMDiffAt (hU.mem_nhds hUx)).contMDiffWithinAt

/-- Evaluation on a smooth coset space in any tangent quotient coordinates
intertwining the isotropy differential. -/
theorem invariantTensorCorrespondence (A : Submodule ℝ E)
    (e : (E ⧸ A) ≃ₗ[ℝ] F)
    (ρ : H →* ((E ⧸ A) ≃ₗ[ℝ] (E ⧸ A)))
    (hp : SmoothSubmersion I J qmk)
    (hρ : ∀ (h : H) (w : E ⧸ A), e (ρ h w) =
      mfderiv J J (fun x : Q => (h : G) • x) baseCoset (e w))
    (r s : ℕ) : Correspondence H r s hs A e ρ := by
  let fields : Submodule ℝ (TensorField r s F Q) :=
    { carrier := {T | TensorFieldSmooth T ∧
        ∀ g, TensorFieldInvariantUnder (cosetLeftValue H hs g) T}
      zero_mem' := ⟨fun _ _ => contMDiffOn_const, fun g =>
        (invariant_iff hs g _).mpr (fun x => map_zero _)⟩
      add_mem' := by
        intro T S hT hS
        refine ⟨fun a q => (hT.1 a q).add (hS.1 a q), fun g =>
          (invariant_iff hs g _).mpr fun x => ?_⟩
        exact (map_add _ _ _).trans (congrArg₂ (· + ·)
          ((invariant_iff hs g _).mp (hT.2 g) x)
          ((invariant_iff hs g _).mp (hS.2 g) x))
      smul_mem' := by
        intro c T hT
        refine ⟨fun a q => ?_, fun g => (invariant_iff hs g _).mpr fun x => ?_⟩
        · exact (contMDiffOn_const (c := c)).mul (hT.1 a q)
        · exact (map_smul _ _ _).trans (congrArg (c • ·)
            ((invariant_iff hs g _).mp (hT.2 g) x)) }
  let fixed : Submodule ℝ (Tensor r s (E ⧸ A)) :=
    { carrier := {t | ∀ h, tensorTransport (ρ h) t = t}
      zero_mem' := fun _ => map_zero _
      add_mem' := fun ht hu h => (map_add _ _ _).trans (congrArg₂ (· + ·) (ht h) (hu h))
      smul_mem' := fun c _ ht h => (map_smul _ _ _).trans (congrArg (c • ·) (ht h)) }
  have hIntertwine (h : H) : (ρ h).trans e = e.trans (D (h : G) baseCoset) :=
    LinearEquiv.ext (hρ h)
  have htransport (h : H) (t : Tensor r s (E ⧸ A)) :
      tensorTransport e (tensorTransport (ρ h) t) =
        tensorTransport (D (h : G) baseCoset) (tensorTransport e t) := by
    calc
      _ = tensorTransport ((ρ h).trans e) t := tensorTransport_trans (ρ h) e t
      _ = tensorTransport (e.trans (D (h : G) baseCoset)) t :=
        congrArg (fun k : (E ⧸ A) ≃ₗ[ℝ] F => tensorTransport k t) (hIntertwine h)
      _ = _ := (tensorTransport_trans e (D (h : G) baseCoset) t).symm
  have transport_at (T : fields) (g : G) (x : Q) :
      tensorTransport (D g x) (T.val x) = T.val (g • x) :=
    (invariant_iff hs g _).mp (T.property.2 g) x
  let l : fields →ₗ[ℝ] fixed :=
    { toFun := fun T => ⟨tensorTransport e.symm (T.val baseCoset), by
        intro h
        apply (tensorTransport e).injective
        have cancel : tensorTransport e (tensorTransport e.symm (T.val baseCoset)) =
            T.val baseCoset := by
          let u : Tensor r s F := T.val baseCoset
          change tensorTransport e (tensorTransport e.symm u) = u
          rw [tensorTransport_trans, LinearEquiv.symm_trans_self, tensorTransport_refl]
        rw [htransport, cancel, transport_at, coset_subgroup_base]⟩
      map_add' := fun T S => Subtype.ext (map_add (tensorTransport e.symm) (T.val baseCoset) (S.val baseCoset))
      map_smul' := fun c T => Subtype.ext (map_smul (tensorTransport e.symm) c (T.val baseCoset)) }
  have hfixed (t : fixed) (h : H) :
      tensorTransport (D (h : G) baseCoset) (tensorTransport e t.val) = tensorTransport e t.val :=
    (htransport h t.val).symm.trans (congrArg (tensorTransport e) (t.property h))
  let extension (t : fixed) : fields := ⟨extendTensor hs (tensorTransport e t.val),
    smooth_extendTensor hs hp (hfixed t), invariant_extendTensor hs (hfixed t)⟩
  have hright (t : fixed) : l (extension t) = t := by
    apply Subtype.ext
    change tensorTransport e.symm (extendTensor hs (tensorTransport e t.val) (qmk 1)) = t.val
    rw [extendTensor_mk hs (hfixed t), derivative_one, tensorTransport_refl,
      tensorTransport_trans, LinearEquiv.self_trans_symm, tensorTransport_refl]
  have hinj : Injective l := by
    intro T S h
    have hb : T.val baseCoset = S.val baseCoset := (tensorTransport e.symm).injective (congrArg Subtype.val h)
    apply Subtype.ext
    funext x
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
    rw [← coset_action_base g, ← transport_at T, ← transport_at S, hb]
  let equiv := LinearEquiv.ofBijective l ⟨hinj, fun t => ⟨extension t, hright t⟩⟩
  refine ⟨fields, fixed, equiv, fun _ => Iff.rfl, fun _ => Iff.rfl, fun _ => rfl, ?_⟩
  intro t g
  have h : equiv.symm t = extension t := hinj ((equiv.apply_symm_apply t).trans (hright t).symm)
  rw [h]
  exact extendTensor_mk hs (hfixed t) g

end Quotient

theorem exists_invariantTensorCorrespondence : exists_invariantTensorCorrespondenceType := by
  intro E G _ _ _ _ _ _ _ _ _ _ H hH
  obtain ⟨t, s, A, B, hA, hAB, c, m, _, hp, hs, _, _, e, ρ, he, hρ, hIntertwine⟩ :=
    exists_cosetIsotropy (E := E) H hH
  let := t
  let := s
  let := c
  let := m
  exact ⟨t, s, A, B, hA, hAB, c, m, hp, hs, e, ρ, he, hρ,
    fun r s => invariantTensorCorrespondence hs A e ρ hp hIntertwine r s⟩

end GeoEleven
