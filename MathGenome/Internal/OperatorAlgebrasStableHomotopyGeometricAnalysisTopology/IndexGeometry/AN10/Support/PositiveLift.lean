import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.Support.PositiveLift
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.AN10.C05.Predual
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.AN10.C03.Domination
import Batteries.Tactic.OpenPrivate

noncomputable section
namespace IndexGeometry.AN10.C05
open Star.Spec TraceClass ExpandedFA.TraceIdeals.TraceClassDefinitions
open scoped InnerProductSpace ComplexOrder
open private square_iff from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.AN10.Support.TraceDual
universe u v
variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private def amp (T : Operator H) : Operator (Vectors H) :=
  LinearMap.mkContinuous
    { toFun := diagonal H T
      map_add' := by
        intro x y
        apply lp.ext
        funext i
        exact map_add T _ _
      map_smul' := by
        intro c x
        apply lp.ext
        funext i
        exact map_smul T c _ }
    ‖T‖ (by
      intro x
      have e : ‖‖T‖ • x‖ = ‖T‖ * ‖x‖ := by rw [norm_smul, Real.norm_of_nonneg (norm_nonneg _)]
      rw [← e]
      apply lp.norm_mono (by norm_num)
      intro i
      change ‖T (x i)‖ ≤ ‖‖T‖ • x i‖
      rw [norm_smul, Real.norm_of_nonneg (norm_nonneg _)]
      exact T.le_opNorm _)

private def amplify (M : StarSubalgebra ℂ (Operator H)) :
    M →⋆ₙₐ[ℂ] Operator (Vectors H) where
  toFun a := amp a.val
  map_zero' := by ext x i; rfl
  map_add' := by intros; ext x i; rfl
  map_smul' := by intros; ext x i; rfl
  map_mul' := by intros; ext x i; rfl
  map_star' := by
    intro a
    apply (ContinuousLinearMap.eq_adjoint_iff _ _).2
    intro x y
    rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
    exact tsum_congr fun i => ContinuousLinearMap.adjoint_inner_left a.val (y i) (x i)


open private coeff from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.AN10.C03.Domination
private theorem cyclicVector {A : Type v} [CStarAlgebra A]
    (π : A →⋆ₙₐ[ℂ] Operator H) (z : H) (hz : π 1 z = z)
    (φ : A →L[ℂ] ℂ) (hp : ∀ a, 0 ≤ φ (star a * a))
    (hd : ∀ a, φ (star a * a) ≤ ⟪z, π (star a * a) z⟫_ℂ) :
    ∃ v : H, ∀ a, φ a = ⟪v, π a v⟫_ℂ := by
  let f : A →ₗ[ℂ] H :=
    { toFun := fun a => π a z
      map_add' := by intros; simp
      map_smul' := by intros; simp }
  let K := (LinearMap.range f).topologicalClosure
  have hc : IsClosed (K : Set H) := Submodule.isClosed_topologicalClosure _
  let : CompleteSpace K := hc.completeSpace_coe
  have inv (a : A) : ∀ x ∈ K, π a x ∈ K := by
    intro x hx
    refine closure_minimal (t := (π a) ⁻¹' (K : Set H)) ?_
      (hc.preimage (π a).continuous) hx
    rintro _ ⟨b, rfl⟩
    apply Submodule.le_topologicalClosure
    exact ⟨a*b, by change π (a*b) z = π a (π b z); rw [map_mul]; rfl⟩
  let ρ : A →⋆ₙₐ[ℂ] Operator K :=
    { toFun := fun a => (π a).restrict (inv a)
      map_zero' := by
        ext x
        change π 0 x.val = 0
        rw [map_zero]; rfl
      map_add' := by
        intro a b
        ext x
        change π (a+b) x.val = π a x.val + π b x.val
        rw [map_add]; rfl
      map_smul' := by
        intro c a
        ext x
        change π (c • a) x.val = c • π a x.val
        rw [map_smul]; rfl
      map_mul' := by
        intro a b
        ext x
        change π (a*b) x.val = π a (π b x.val)
        rw [map_mul]; rfl
      map_star' := by
        intro a
        apply (ContinuousLinearMap.eq_adjoint_iff _ _).2
        intro x y
        change ⟪π (star a) x.val, y.val⟫_ℂ = ⟪x.val, π a y.val⟫_ℂ
        rw [map_star]
        exact ContinuousLinearMap.adjoint_inner_left _ _ _ }
  let w : K := ⟨z, Submodule.le_topologicalClosure _ (show z ∈ LinearMap.range f from ⟨1,hz⟩)⟩
  have cy : DenseRange (fun a => ρ a w) := by
    intro x
    rw [Topology.IsEmbedding.subtypeVal.closure_eq_preimage_closure_image, ← Set.range_comp]
    exact x.property
  let ω := coeff π z 1
  obtain ⟨E,hE⟩ := C03.Domination.correspondence A K ρ w ω cy (fun _ => rfl)
  obtain ⟨D,hD⟩ := E.surjective ⟨φ,hp,fun a => sub_nonneg.mpr (hd a)⟩
  refine ⟨(CFC.sqrt D.val w).val, fun a => ?_⟩
  have he := (hE D a).2
  rw [hD] at he
  exact he

private lemma midpoint (x y : H) (h : 0 ≤ ⟪x,y⟫_ℂ) :
    ⟪x,y⟫_ℂ ≤ ⟪(2:ℂ)⁻¹ • (x+y), (2:ℂ)⁻¹ • (x+y)⟫_ℂ := by
  have e : starRingEnd ℂ ⟪x,y⟫_ℂ = ⟪x,y⟫_ℂ := by
    apply Complex.ext
    · rfl
    change -(⟪x,y⟫_ℂ).im = (⟪x,y⟫_ℂ).im
    rw [← (Complex.nonneg_iff.mp h).2, neg_zero]
  have k : 0 ≤ ⟪x-y,x-y⟫_ℂ := Complex.nonneg_iff.mpr
    ⟨inner_self_nonneg (𝕜 := ℂ), (inner_self_im (𝕜 := ℂ) _).symm⟩
  rw [inner_sub_left, inner_sub_right, inner_sub_right, ← inner_conj_symm y x, e] at k
  rw [inner_smul_left, inner_smul_right, inner_add_left, inner_add_right,
    inner_add_right, ← inner_conj_symm y x, e]
  apply sub_nonneg.mp
  convert mul_nonneg (show (0:ℂ) ≤ 4⁻¹ by positivity) k using 1
  simp only [map_inv₀, map_ofNat]
  ring

private lemma closedNorm (M : StarSubalgebra ℂ (Operator H)) (hM : Spec.isVonNeumann H M) :
    IsClosed (M : Set (Operator H)) := by
  have hc : @Continuous (Operator H) (Operator H) inferInstance (Spec.wot H) id := by
    apply continuous_induced_rng.mpr
    apply continuous_pi
    intro p
    change Continuous (fun T : Operator H => ⟪p.2, T p.1⟫_ℂ)
    fun_prop
  exact IsClosed.mono (show @IsClosed _ (Spec.wot H) (M : Set (Operator H)) from hM)
    (continuous_id_iff_le.mp hc)

private lemma coefficientVector {A : Type v} [CStarAlgebra A]
    (π : A →⋆ₙₐ[ℂ] Operator H) (h1 : ∀ x, π 1 x = x)
    (φ : A →L[ℂ] ℂ) (hp : ∀ a, 0 ≤ φ (star a * a))
    (x y : H) (he : ∀ a, φ a = ⟪y, π a x⟫_ℂ) :
    ∃ v : H, ∀ a, φ a = ⟪v, π a v⟫_ℂ := by
  let z := (2:ℂ)⁻¹ • (y+x)
  apply cyclicVector π z (h1 z) φ hp
  intro a
  have sq (u v : H) : ⟪u, π (star a * a) v⟫_ℂ = ⟪π a u, π a v⟫_ℂ := by
    rw [map_mul, map_star, mul_apply_eq_comp]
    exact ContinuousLinearMap.adjoint_inner_right _ _ _
  have ha := hp a
  rw [he, sq] at ha
  rw [he, sq, sq, show π a z = (2:ℂ)⁻¹ • (π a y + π a x) by simp [z]]
  exact midpoint _ _ ha

theorem positiveLift : Spec.positiveLift.{u} := by
  intro H _ _ _ M hM φ hp hn
  obtain ⟨_,_,_,_,_,_,hr⟩ := concretePredual H M hM
  obtain ⟨s,hs⟩ := (hr φ.toLinearMap).mp hn
  obtain ⟨x,y,hx,hy,hxy⟩ := expansion H s
  obtain ⟨t,ht,h⟩ := convergence H x y hx hy
  have eq := hxy.unique ht
  subst t
  let X : Vectors H := ⟨x,(square_iff x).mp hx⟩
  let Y : Vectors H := ⟨y,(square_iff y).mp hy⟩
  have he (a : M) : φ a = ⟪Y, amplify M a X⟫_ℂ :=
    (hs a).trans ((h a.val).unique (lp.hasSum_inner (𝕜 := ℂ) Y (amplify M a X)))
  letI : IsClosed (M : Set (Operator H)) := closedNorm M hM
  obtain ⟨v,hv⟩ := coefficientVector (amplify M) (fun _ => rfl) φ hp X Y he
  have hv' : Square (fun i => v i) := (square_iff _).mpr (lp.memℓp v)
  obtain ⟨r,hr',hp'⟩ := TraceClass.diagonal H _ hv'
  obtain ⟨q,hq,htr⟩ := convergence H _ _ hv' hv'
  have eq' := hr'.unique hq
  subst q
  exact ⟨r,hp',fun a => (hv a).trans
    ((lp.hasSum_inner (𝕜 := ℂ) v (amplify M a v)).unique (htr a.val))⟩

end IndexGeometry.AN10.C05
