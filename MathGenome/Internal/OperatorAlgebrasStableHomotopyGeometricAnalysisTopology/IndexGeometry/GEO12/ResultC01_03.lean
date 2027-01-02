import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.ResultC01_03
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.Exterior
import Batteries.Tactic.OpenPrivate

noncomputable section
open scoped Manifold ContDiff
namespace IndexGeometry.GEO12
open Geometry Forms Exterior Support
namespace FormSymbols
set_option maxHeartbeats 800000
variable {M : Manifold} {x : M} {q : ℕ}

section Koszul
variable {K V : Type} [RCLike K] [AddCommGroup V] [Module K V]
  {θ : Tangent M x →ₗ[ℝ] K}

private theorem square {a : Alt K V x q} {b : Alt K V x (q+1)}
    (h : ExteriorMultiply θ a b) : ExteriorMultiply θ b 0 := by
  intro v
  change (0 : V) = ∑ i : Fin (q+2), ((-1:K)^i.val * θ (v i)) • (@id V (b (i.removeNth v)))
  unfold ExteriorMultiply at h
  simp only [h, Finset.smul_sum, ← mul_smul]
  symm
  rw [Fin.sum_sum_eq_sum_triangle_add]
  refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j hj => ?_
  rw [Finset.mem_Ici] at hj
  have e₁ : i.castSucc.succAbove j = j.succ := by simp [Fin.succAbove_of_le_castSucc, hj]
  have e₂ : j.predAbove i.castSucc = i := by simp [Fin.predAbove_of_le_castSucc, hj]
  have e₃ : j.succ.succAbove i = i.castSucc := by simp [Fin.succAbove_of_castSucc_lt, hj]
  change _ • (@id V (a (j.removeNth (i.castSucc.removeNth v)))) +
    _ • (@id V (a (i.removeNth (j.succ.removeNth v)))) = (0 : V)
  rw [Fin.removeNth_removeNth_eq_swap v j i.castSucc, e₁, e₂, ← add_smul]
  simp only [Fin.removeNth_apply, e₁, e₃, Fin.val_castSucc, Fin.val_succ]
  convert zero_smul K _ using 2
  ring

private theorem koszul (hθ : θ ≠ 0) (P : ∀ k, Alt K V x k → Prop)
    (wedge : ∀ k (a : Alt K V x k) b, P k a → ExteriorMultiply θ a b → P (k+1) b)
    (insert : ∀ k (a : Alt K V x (k+1)), P (k+1) a → ∀ (c : K) (w : Tangent M x)
      (b : Alt K V x k), (∀ v, @id V (b v) = c • (@id V (a (Fin.cons w v)))) → P k b) :
    Exact θ V P := by
  let := Module.restrictScalars ℝ K V
  let : SMulCommClass ℝ K V := ⟨fun r k v => smul_comm (algebraMap ℝ K r) k v⟩
  obtain ⟨w, hw⟩ : ∃ w, θ w ≠ 0 := by
    by_contra! h
    exact hθ (LinearMap.ext h)
  refine ⟨?_, ?_, ?_⟩
  · intro k a ha
    obtain ⟨b, hb, hu⟩ := exteriorMultiply_existsUnique θ a
    exact ⟨b, ⟨wedge k a b ha hb, hb⟩, fun d hd => hu d hd.2⟩
  · intro a _ h
    apply AlternatingMap.ext
    intro v
    have e := h (Fin.cons w v)
    rw [Fin.sum_univ_succ] at e
    simp [Fin.zero_succAbove] at e
    exact (smul_eq_zero.mp e.symm).resolve_left hw
  intro k a ha
  constructor
  · intro h
    let b : FormAt x V k := (θ w)⁻¹ • a.curryLeft w
    refine ⟨b, insert k a ha _ w b (fun _ => rfl), ?_⟩
    intro v
    have e := h (Fin.cons w v)
    rw [Fin.sum_univ_succ] at e
    simp only [id, Fin.val_zero, pow_zero, one_mul, Fin.cons_zero, Fin.zero_succAbove,
      Fin.cons_succ, Fin.val_succ, pow_succ, mul_neg_one, neg_mul, neg_smul,
      Finset.sum_neg_distrib, ← sub_eq_add_neg] at e
    have he := sub_eq_zero.mp e.symm
    rw [id, ← inv_smul_smul₀ hw (a v), he, Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [smul_comm]
    exact congrArg (fun t => ((-1 : K)^i.val * θ (v i)) • ((θ w)⁻¹ • (@id V (a t))))
      (Fin.cons_comp_succ_succAbove w v i)
  · rintro ⟨b, _, hb⟩
    exact square hb
end Koszul

section Bidegree
attribute [local instance] comm
variable {V : Type} [AddCommGroup V] [Module ℂ V] {p : ℕ}
  {θ : Tangent M x →ₗ[ℝ] ℂ} {A : ComplexAtlas M}
open Function

private theorem evalWedge {a : Alt ℂ (Alt ℂ V x p) x q}
    {b : Alt ℂ (Alt ℂ V x p) x (q+1)} :
    ExteriorMultiply θ a b ↔ ∀ v u, @id V (b v u) =
      ∑ i : Fin (q+1), ((-1:ℂ)^i.val * θ (v i)) • (@id V (a (i.removeNth v) u)) := by
  let ev (u : Fin p → Tangent M x) : Alt ℂ V x p →+ V :=
    { toFun := fun t => t u
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  constructor
  · intro h v u
    have e := congrArg (ev u) (h v)
    rw [map_sum] at e
    exact e
  · intro h v
    apply AlternatingMap.ext
    intro u
    change ev u _ = ev u _
    rw [map_sum]
    exact h v u

private theorem wedgeType (ht : ∀ v, θ (complexStructure A x v) = -Complex.I * θ v)
    (a : Alt ℂ (Alt ℂ V x p) x q) (b : Alt ℂ (Alt ℂ V x p) x (q+1))
    (ha : ofType A p q a) (hb : ExteriorMultiply θ a b) : ofType A p (q+1) b := by
  have h := evalWedge.mp hb
  intro v u
  constructor
  · intro i
    simp only [id] at h ⊢
    rw [h, h, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases e : i = j
    · subst i
      rw [Fin.removeNth_update, update_self, ht, ← mul_smul]
      congr 1
      ring
    rw [update_of_ne (Ne.symm e)]
    obtain ⟨k,rfl⟩ := Fin.exists_succAbove_eq e
    rw [Fin.removeNth_update_succAbove, smul_comm]
    exact congrArg (fun t : V => ((-1:ℂ)^j.val * θ (v j)) • t) ((ha (j.removeNth v) u).1 k)
  · intro i
    simp only [id] at h ⊢
    rw [h, h, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [smul_comm]
    exact congrArg (fun t : V => ((-1:ℂ)^j.val * θ (v j)) • t) ((ha (j.removeNth v) u).2 i)

private theorem insertType (a : Alt ℂ (Alt ℂ V x p) x (q+1)) (ha : ofType A p (q+1) a)
    (c : ℂ) (w : Tangent M x) (b : Alt ℂ (Alt ℂ V x p) x q)
    (hb : ∀ v, @id (Alt ℂ V x p) (b v) = c • (@id (Alt ℂ V x p) (a (Fin.cons w v)))) :
    ofType A p q b := by
  have e (v u) : @id V (b v u) = c • (@id V (a (Fin.cons w v) u)) :=
    congrArg (fun t : Alt ℂ V x p => t u) (hb v)
  intro v u
  constructor
  · intro i
    simp only [id] at e ⊢
    rw [e, e, Fin.cons_update, smul_comm]
    exact congrArg (fun t : V => c • t) ((ha (Fin.cons w v) u).1 i.succ)
  · intro i
    simp only [id] at e ⊢
    rw [e, e, smul_comm]
    exact congrArg (fun t : V => c • t) ((ha (Fin.cons w v) u).2 i)
end Bidegree

open DolbeaultSquare
open private chartInv from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.DolbeaultSquare

private theorem antiScaleJ (A : ComplexAtlas M) (ξ : Cotangent M x) (v : Tangent M x) :
    (Complex.I • antiPart A ξ) (complexStructure A x v) =
      -Complex.I * (Complex.I • antiPart A ξ) v := by
  have j2 : complexStructure A x (complexStructure A x v) = -v := by
    have hinv (u : Tangent M x) : chartVector A x x (push A x x u) = u :=
      (chartInv x x (A.cover x)).inverse_apply_eq.mpr rfl
    rw [← hinv (complexStructure A x (complexStructure A x v)), pushJ A (A.cover x),
      pushJ A (A.cover x), smul_smul, Complex.I_mul_I, neg_one_smul, ← map_neg, hinv]
  simp only [antiPart, LinearMap.smul_apply, LinearMap.add_apply, LinearMap.comp_apply,
    j2, map_neg, smul_eq_mul]
  ring_nf
  simp [Complex.I_sq]
  ring

theorem antiPart_ne_zero (A : ComplexAtlas M) {ξ : Cotangent M x} (hξ : ξ ≠ 0) :
    antiPart A ξ ≠ 0 := by
  intro e
  apply hξ
  apply LinearMap.ext
  intro v
  have he := LinearMap.congr_fun e v
  simp [antiPart] at he
  have hr := congrArg Complex.re he
  simpa using hr

open Transport.Native

/-- Taking the imaginary part of the normalized phase gives a real test
function. The unscaled real symbol acquires a factor i on complexification. -/
theorem realTest (hc : Closed M) (ξ : Cotangent M x) : realPhase ξ := by
  obtain ⟨g,hg,hz,hd⟩ := phases hc x ξ
  let f := Complex.imCLM ∘ g
  have hf : ScalarOn M Set.univ f := Complex.imCLM.contMDiff.comp_contMDiffOn hg
  have hx : f x = 0 := by simp [f,hz]
  have df (v) : @id ℝ (mfderiv M.model 𝓘(ℝ, ℝ) f x v) = ξ v := by
    unfold f
    rw [mfderiv_comp x Complex.imCLM.differentiableAt.mdifferentiableAt
      ((hg.contMDiffAt (by simp)).mdifferentiableAt (by simp)),
      mfderiv_eq_fderiv, ContinuousLinearMap.fderiv]
    change (@id ℂ (mfderiv M.model 𝓘(ℝ, ℂ) g x v)).im = _
    simp [hd]
  let U := (extChartAt M.model x).source
  have ho : IsOpen U := by
    unfold U
    rw [extChartAt_source]
    exact (chartAt _ x).open_source
  have hu : x ∈ U := mem_extChartAt_source x
  refine ⟨f,hf,hx,df,?_,?_⟩
  · intro k a b ha hb v
    change b x v = _
    rw [hb.2.2]
    refine Finset.sum_congr rfl fun i _ => ?_
    let X := fun j => extend x (v (i.succAbove j))
    let t : M → ℝ := fun y => a y (fun j => X j y)
    have ht : MDifferentiableAt M.model 𝓘(ℝ, ℝ) t x :=
      ((ha U ho X (fun _ => extend_smooth x _)).contMDiffAt (ho.mem_nhds hu)).mdifferentiableAt
        (by simp)
    have h := (hf.contMDiffAt (x := x) (by simp)).mdifferentiableAt (by simp)
    change (-1:ℝ)^i.val * (@id ℝ (mfderiv M.model 𝓘(ℝ, ℝ) (f*t) x (v i))) = _
    rw [(h.hasMFDerivAt.mul' ht.hasMFDerivAt).mfderiv]
    change (-1:ℝ)^i.val * (f x * _ + (@id ℝ (mfderiv M.model 𝓘(ℝ, ℝ) f x (v i))) * t x) = _
    rw [df, hx]
    simp [t,X,extend_self,mul_assoc]
  · intro E D k a b ha hb v
    rw [hb.2.2]
    refine Finset.sum_congr rfl fun i _ => ?_
    let X := fun j => extend x (v (i.succAbove j))
    have hs := ha U ho X (fun _ => extend_smooth x _)
    have h := congrArg (@id (E.fiber x))
      (D.leibniz U ho f _ (hf.mono (Set.subset_univ _)) hs x hu (v i))
    change (-1:ℝ)^i.val • (@id (E.fiber x)
      (D.D (fun y => f y • (a y (fun j => X j y))) x (v i))) = _
    rw [h, df, hx, zero_smul, add_zero]
    simp only [X,extend_self,id,mul_smul]

private theorem phaseGraph : dolPhase := by
  intro N y ξ f hf A E H p q α β hb ha
  exact ⟨ha.2 y, evalWedge.mpr (dolbeaultSymbol hf H α β hb ha)⟩

private theorem full {K : Type} [RCLike K] {θ : Tangent M x →ₗ[ℝ] K}
    (hθ : θ ≠ 0) (V : Type) [AddCommGroup V] [Module K V] :
    Exact θ V (fun _ _ => True) :=
  koszul hθ _ (by intros; trivial) (by intros; trivial)

private theorem twisted (A : ComplexAtlas M) {ξ : Cotangent M x} (hξ : ξ ≠ 0)
    {E : SmoothBundle M ℂ} (H : HolomorphicBundle A E) (p : ℕ) : dolExact A H p ξ :=
  koszul (smul_ne_zero Complex.I_ne_zero (antiPart_ne_zero A hξ)) _
    (fun _ => wedgeType (antiScaleJ A ξ)) (fun _ => insertType)

end FormSymbols
open FormSymbols

theorem resultC01_03 : Specs.IndexGeometry.GEO12.resultC01_03 := by
  refine ⟨scalarSquare, flatSquare, dolbeaultSquare, phases, scalarSymbol, flatSymbol,
    phaseGraph, ?_⟩
  intro M hc x ξ hξ θ
  have ht : θ ≠ 0 := by
    apply smul_ne_zero Complex.I_ne_zero
    intro e
    apply hξ
    ext v
    simpa using LinearMap.congr_fun e v
  refine ⟨full ht ℂ, fun _ _ => full ht _, realTest hc ξ, full hξ ℝ,
    fun _ _ => ⟨full hξ _, full ht _⟩, ?_⟩
  intro A
  exact ⟨antiPart_ne_zero A hξ, fun p =>
    ⟨twisted A hξ (trivialHolomorphic A) p, fun H => twisted A hξ H p⟩⟩

end IndexGeometry.GEO12
