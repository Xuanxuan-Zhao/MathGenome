import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.ResultC05_05
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.ResultC03_01
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.ResultC05_02

noncomputable section
namespace IndexGeometry.GEO12.C05_05
open Geometry Spin Heat MeasureTheory Module
open ExpandedFA.TraceIdeals.TraceClassDefinitions
open scoped InnerProductSpace
attribute [local instance] meas
set_option maxHeartbeats 420000
variable {H ι S : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [AddCommGroup S] [Module ℂ S]

section Algebra
variable (D J : End ℂ S) (j : S →ₗ[ℂ] H) (b : HilbertBasis ι ℂ H) (e : ι → ℝ)
  (φ : ι → S)

private def level (r : ℝ) := End.eigenspace (D * D) (r : ℂ)

private lemma memLevel {r : ℝ} {s : S} : s ∈ level D r ↔ D (D s) = (r : ℂ) • s :=
  End.mem_eigenspace_iff (f := D * D) (μ := (r : ℂ)) (x := s)

private lemma levelD (r : ℝ) (s : S) (hs : s ∈ level D r) : D s ∈ level D r := by
  change D s ∈ End.eigenspace _ _
  rw [End.mem_eigenspace_iff]
  change D (D (D s)) = _
  rw [(memLevel D).mp hs, map_smul]

private lemma levelJ (ho : ∀ s, D (J s) = -J (D s)) (r : ℝ)
    (s : S) (hs : s ∈ level D r) : J s ∈ level D r := by
  apply (memLevel D).mpr
  rw [ho, map_neg, ho, neg_neg, (memLevel D).mp hs, map_smul]

private def grade (ho : ∀ s, D (J s) = -J (D s)) (r : ℝ) : End ℂ (level D r) :=
  J.restrict (levelJ D J ho r)

/-- On a nonzero level, cyclicity moves one copy of D past the grading.
The resulting minus sign forces the trace to vanish. -/
private lemma cancel (ho : ∀ s, D (J s) = -J (D s)) (r : ℝ) (hr : r ≠ 0)
    [FiniteDimensional ℂ (level D r)] : LinearMap.trace ℂ _ (grade D J ho r) = 0 := by
  let A : End ℂ (level D r) := D.restrict (levelD D r)
  let B := grade D J ho r
  have h₁ : A * (A * B) = (r : ℂ) • B := by
    apply LinearMap.ext
    intro s
    exact Subtype.ext ((memLevel D).mp (B s).property)
  have h₂ : (A * B) * A = -((r : ℂ) • B) := by
    apply LinearMap.ext
    intro s
    apply Subtype.ext
    change D (J (D s.val)) = -((r : ℂ) • J s.val)
    rw [ho, (memLevel D).mp s.property, map_smul]
  have h := LinearMap.trace_mul_comm ℂ A (A * B)
  rw [h₁,h₂,map_neg,map_smul,smul_eq_mul] at h
  exact (mul_eq_zero.mp (by linear_combination h / 2 :
    (r : ℂ) * LinearMap.trace ℂ _ B = 0)).resolve_left (Complex.ofReal_ne_zero.mpr hr)

omit [CompleteSpace H] in
/-- The smooth eigenspace has the coordinate expansion obtained by keeping
exactly its indices in the Hilbert basis. Use the rank-one trace formula
to compute the grading trace in these coordinates. -/
private lemma blockTrace (hi : Function.Injective j)
    (hs : ∀ s t, ⟪j s, j (D t)⟫_ℂ = ⟪j (D s), j t⟫_ℂ)
    (ho : ∀ s, D (J s) = -J (D s))
    (hb : ∀ i, j (φ i) = b i) (he : ∀ i, D (D (φ i)) = (e i : ℂ) • φ i)
    (r : ℝ) (hf : {i | e i = r}.Finite) :
    FiniteDimensional ℂ (level D r) ∧
    (∑' i : e ⁻¹' {r}, ⟪b i, j (J (φ i))⟫_ℂ) =
      LinearMap.trace ℂ _ (grade D J ho r) := by
  classical
  let : Fintype (e ⁻¹' {r}) := hf.fintype
  let V := level D r
  let v : (e ⁻¹' {r}) → V := fun i => ⟨φ i, (memLevel D).mpr (by
    rw [he, show e i = r from i.property])⟩
  let c (i : e ⁻¹' {r}) : V →ₗ[ℂ] ℂ :=
    (innerSL ℂ (b i)).toLinearMap.comp (j.comp V.subtype)
  have expand (s : V) : ∑ i, c i s • v i = s := by
    apply Subtype.ext
    apply hi
    rw [Submodule.coe_sum, map_sum]
    simp only [Submodule.coe_smul_of_tower, map_smul, v, hb]
    have h := b.hasSum_repr (j s.val)
    have hz (i) (hne : i ∉ e ⁻¹' {r}) : b.repr (j s.val) i • b i = 0 := by
      have hh := (hs (φ i) (D s.val)).trans (hs (D (φ i)) s.val)
      rw [(memLevel D).mp s.property,
        he, map_smul,map_smul,inner_smul_right,inner_smul_left,Complex.conj_ofReal,hb] at hh
      have hn : (r : ℂ) - e i ≠ 0 := sub_ne_zero.mpr
        (Complex.ofReal_injective.ne (Ne.symm (show e i ≠ r from hne)))
      have heq : ⟪b i, j s.val⟫_ℂ = 0 :=
        (mul_eq_zero.mp (show ((r : ℂ) - e i) * ⟪b i, j s.val⟫_ℂ = 0 by
          rw [sub_mul,hh,sub_self])).resolve_left hn
      rw [b.repr_apply_apply,heq,zero_smul]
    have ht := (hasSum_subtype_iff_of_support_subset (s := e ⁻¹' {r})
      (Function.support_subset_iff'.mpr hz)).mpr h
    simpa [c, b.repr_apply_apply] using ht.tsum_eq
  have : FiniteDimensional ℂ V := Module.Finite.of_injective (LinearMap.pi c) (by
    intro x y h
    exact (expand x).symm.trans ((Finset.sum_congr rfl fun i _ =>
      congrArg (fun z : ℂ => z • v i) (congrFun h i)).trans (expand y)))
  refine ⟨inferInstanceAs (FiniteDimensional ℂ V), ?_⟩
  let B := grade D J ho r
  have eq : B = ∑ i, (c i).smulRight (B (v i)) := by
    apply LinearMap.ext
    intro x
    simpa only [map_sum,map_smul,LinearMap.sum_apply,LinearMap.smulRight_apply] using
      congrArg B (expand x).symm
  change _ = LinearMap.trace ℂ V B
  rw [eq,map_sum,tsum_fintype]
  simp only [LinearMap.trace_smulRight]
  rfl

omit [CompleteSpace H] in
private lemma zeroLevel (hi : Function.Injective j)
    (hs : ∀ s t, ⟪j s, j (D t)⟫_ℂ = ⟪j (D s), j t⟫_ℂ) : level D 0 = D.ker := by
  ext s
  simp only [level,End.mem_eigenspace_iff,Complex.ofReal_zero,zero_smul,
    End.mul_apply,LinearMap.mem_ker]
  constructor
  · intro h
    have he := hs s (D s)
    rw [h,map_zero,inner_zero_right] at he
    exact hi ((inner_self_eq_zero.mp he.symm).trans (map_zero j).symm)
  · intro h
    rw [h,map_zero]

/-- The two chirality projections on the zero level factor through the
corresponding smooth kernels. Their traces give the two dimensions. -/
private lemma kernelTrace
    (D J : End ℂ S) (ho : ∀ s, D (J s) = -J (D s))
    (hJ : ∀ s, J (J s) = s) (hk : level D 0 = D.ker)
    [FiniteDimensional ℂ (level D 0)] :
    FiniteDimensional ℂ ↥((D.ker ⊓ End.eigenspace J 1)) ∧ FiniteDimensional ℂ ↥((D.ker ⊓ End.eigenspace J (-1))) ∧
    LinearMap.trace ℂ _ (grade D J ho 0) =
      (finrank ℂ ↥((D.ker ⊓ End.eigenspace J 1)) : ℂ) - finrank ℂ ↥((D.ker ⊓ End.eigenspace J (-1))) := by
  let V := level D 0
  have instV : FiniteDimensional ℂ V := inferInstanceAs (FiniteDimensional ℂ (level D 0))
  have le (z : ℂ) : (D.ker ⊓ End.eigenspace J z) ≤ V := inf_le_left.trans hk.ge
  let i (z : ℂ) := Submodule.inclusion (le z)
  have fin (z : ℂ) : FiniteDimensional ℂ ↥((D.ker ⊓ End.eigenspace J z)) :=
    Module.Finite.of_injective (i z) (Submodule.inclusion_injective _)
  let B := grade D J ho 0
  have aux (z : ℂ) (hz : z*z = 1) :
      LinearMap.trace ℂ V ((2 : ℂ)⁻¹ • (1 + z • B)) =
        (finrank ℂ ↥((D.ker ⊓ End.eigenspace J z)) : ℂ) := by
    let := fin z
    let P : End ℂ V := (2 : ℂ)⁻¹ • (1 + z • B)
    have mem (s : V) : (P s).val ∈ (D.ker ⊓ End.eigenspace J z) := by
      refine ⟨show (P s).val ∈ D.ker from hk ▸ (P s).property, End.mem_eigenspace_iff.mpr ?_⟩
      change J ((2 : ℂ)⁻¹ • (s.val + z • J s.val)) =
        z • ((2 : ℂ)⁻¹ • (s.val + z • J s.val))
      rw [map_smul,map_add,map_smul,hJ,smul_comm z,smul_add z,smul_smul z z,hz,one_smul,add_comm]
    let p := (V.subtype.comp P).codRestrict ((D.ker ⊓ End.eigenspace J z)) mem
    have hp : p.comp (i z) = 1 := by
      apply LinearMap.ext
      intro s
      apply Subtype.ext
      change (2 : ℂ)⁻¹ • (s.val + z • J s.val) = s.val
      rw [(End.mem_eigenspace_iff (f := J) (μ := z)).mp s.property.2,smul_smul,hz,one_smul,← two_smul ℂ,
        inv_smul_smul₀ (by norm_num : (2 : ℂ) ≠ 0)]
    change LinearMap.trace ℂ V ((i z).comp p) = _
    rw [LinearMap.trace_comp_comm' (R := ℂ) (M := V) p (i z),hp,LinearMap.trace_one]
  refine ⟨fin 1,fin (-1),?_⟩
  rw [← aux 1 (by norm_num), ← aux (-1) (by norm_num)]
  simp only [map_smul,map_add,smul_eq_mul]
  change LinearMap.trace ℂ V B = _
  ring
end Algebra

theorem zeroKernel : zero := by
  classical
  intro M g E C hd μ H _ _ _ j hj
  let : CompactSpace M := C.closed.1
  have : IsEmpty (Fin M.dim) := by rw [hd]; infer_instance
  have : DiscreteTopology M := by
    apply discreteTopology_iff_isOpen_singleton.mpr
    intro x
    let c := chartAt (SmoothManifolds.ModelData.ModelSpace M.dim M.kind) x
    have hx : x ∈ c.source := mem_chart_source _ _
    have eq : c.source = {x} := Set.eq_singleton_iff_unique_mem.mpr
      ⟨hx, fun y hy => c.injOn hy hx (Subtype.ext (Subsingleton.elim _ _))⟩
    exact eq ▸ c.open_source
  have : Finite M := finite_of_compact_of_discrete
  have : ∀ x, FiniteDimensional ℂ (E.fiber x) := fun x => Module.Finite.of_injective
    (E.coord x x).toLinearMap (E.coord x x).injective
  have : FiniteDimensional ℂ E.sections := by infer_instance
  have sur : Function.Surjective j := by
    intro x
    have hx : x ∈ closure (j.range : Set H) := hj.2.1 x
    rwa [j.range.closed_of_finiteDimensional.closure_eq] at hx
  have : FiniteDimensional ℂ H := Module.Finite.of_surjective j sur
  let b := (stdOrthonormalBasis ℂ H).toHilbertBasis
  choose φ hφ using fun i => sur (b i)
  let d (y : M) (i : Fin (finrank ℂ H)) : Module.Dual ℂ (E.fiber y) :=
    { toFun := fun v => C.h.h y v ((φ i).val y)
      map_add' := fun v w => C.h.add y v w _
      map_smul' := fun c v => C.h.linear y c v _ }
  let K : Kernel E := fun _ x y => ∑ i, (d y i).smulRight ((φ i).val x)
  refine ⟨K,_,inferInstance,b,fun _ => 0,φ,fun i => ⟨hφ i,?_⟩,
    fun r => Set.toFinite _,fun t ht => ⟨(hasSum_fintype _).summable,fun i => ?_,?_⟩⟩
  · funext x
    simp [dirac,Spin.contraction]
  · simp
  · intro x y v F
    convert! hasSum_fintype _ using 1
    simp [K,LinearMap.sum_apply,d]
    infer_instance

variable {M : Manifold} {g : RiemannianMetric M} {E : SmoothBundle M ℂ}
    {C : CliffordModule g E} (G : Grading C)

private lemma diagonalExpansion (φ : ι → E.sections) (w : ι → ℂ)
    (x : M) (A : End ℂ (E.fiber x))
    (h : ∀ v (F : Module.Dual ℂ (E.fiber x)), HasSum
      (fun i => w i * C.h.h x v ((φ i).val x) * F ((φ i).val x)) (F (A v))) :
    HasSum (fun i => w i * C.h.h x (G.gamma x ((φ i).val x)) ((φ i).val x))
      (supertrace G x A) := by
  have inst : FiniteDimensional ℂ (E.fiber x) := Module.Finite.of_injective
    (E.coord x x).toLinearMap (E.coord x x).injective
  let d (i : ι) : Module.Dual ℂ (E.fiber x) :=
    { toFun := fun v => C.h.h x v ((φ i).val x)
      map_add' := fun v u => C.h.add x v u _
      map_smul' := fun c v => C.h.linear x c v _ }
  let U (i : ι) := w i • (d i).smulRight (G.gamma x ((φ i).val x))
  have ht (i) : w i * C.h.h x (G.gamma x ((φ i).val x)) ((φ i).val x) =
      LinearMap.trace ℂ _ (U i) := by
    unfold U
    rw [map_smul,LinearMap.trace_smulRight]
    rfl
  simp only [ht,supertrace,LinearMap.trace_eq_matrix_trace ℂ (Module.Basis.ofEquivFun (E.coord x x)),
    Matrix.trace,Matrix.diag_apply,LinearMap.toMatrix_apply,Module.Basis.ofEquivFun_repr_apply,
    Module.Basis.coe_ofEquivFun]
  apply hasSum_sum
  intro k _
  let F := (LinearMap.proj k).comp ((E.coord x x).toLinearMap.comp (G.gamma x))
  simpa only [U,LinearMap.smul_apply,LinearMap.smulRight_apply,map_smul,Pi.smul_apply,
    smul_eq_mul,mul_assoc,d,F,LinearMap.comp_apply,LinearEquiv.coe_coe,LinearMap.proj_apply,
    End.mul_apply] using! h ((E.coord x x).symm (Pi.single k 1)) F

private lemma gradeBound (x : M) (u : E.fiber x) :
    ‖C.h.h x (G.gamma x u) u‖ ≤ (C.h.h x u u).re := by
  have pos (v : E.fiber x) : 0 ≤ (C.h.h x v v).re := by
    by_cases h : v = 0
    · have hz : C.h.h x 0 0 = 0 := by simpa using C.h.linear x 0 0 0
      simp [h,hz]
    exact (C.h.positive x v h).le
  have ha (a b c : E.fiber x) : C.h.h x a (b+c) = C.h.h x a b + C.h.h x a c := by
    rw [C.h.hermitian,C.h.add,star_add,← C.h.hermitian,← C.h.hermitian]
  have hn (a b : E.fiber x) : C.h.h x (-a) b = -C.h.h x a b := by
    simpa using C.h.linear x (-1) a b
  have hm (a b : E.fiber x) : C.h.h x a (-b) = -C.h.h x a b := by
    rw [C.h.hermitian,hn,star_neg,← C.h.hermitian]
  have hh : ((C.h.h x (G.gamma x u) u).re : ℂ) = C.h.h x (G.gamma x u) u :=
    Complex.conj_eq_iff_re.mp ((C.h.hermitian x _ _).symm.trans (G.symmetric x u u).symm)
  rw [← hh,Complex.norm_real,Real.norm_eq_abs,abs_le]
  have h₁ := pos (u + G.gamma x u)
  have h₂ := pos (u + -(G.gamma x u))
  have sq : G.gamma x (G.gamma x u) = u := LinearMap.congr_fun (G.square x) u
  simp only [C.h.add,ha,hn,hm,← G.symmetric,sq,Complex.add_re,Complex.neg_re] at h₁ h₂
  constructor <;> linarith

open Heat.Spectrum Heat.C03_01

omit [CompleteSpace H] in
private lemma basisDense (b : HilbertBasis ι ℂ H) :
    Dense (Submodule.span ℂ (Set.range b) : Set H) := by
  intro x
  change x ∈ (Submodule.span ℂ (Set.range b)).topologicalClosure
  rw [b.dense_span]
  exact Submodule.mem_top

omit [CompleteSpace H] in
private lemma multiplier (b : HilbertBasis ι ℂ H) (w : ι → ℂ) (T : H →L[ℂ] H)
    (h : ∀ x i, pairing (T x) (b i) = w i * pairing x (b i)) (i : ι) :
    T (b i) = w i • b i := by
  classical
  apply coords_ext b
  intro k
  rw [h,pairing,pairing,inner_smul_right,orthonormal_iff_ite.mp b.orthonormal]
  by_cases hk : k = i <;> simp [hk]

private lemma operatorTrace (b : HilbertBasis ι ℂ H) (w : ι → ℂ) (T R : H →L[ℂ] H)
    (hw : Summable (fun i => ‖w i‖)) (ht : ∀ i, T (b i) = w i • b i) :
    IsTraceClass (R * T) ∧ HasSum (fun i => w i * ⟪b i, R (b i)⟫_ℂ) (trace (R * T)) := by
  obtain ⟨U,hU,hu,_⟩ := traceMultiplier b hw
  have eq : T = U := ContinuousLinearMap.ext_on (basisDense b) (by
    rintro _ ⟨i,rfl⟩
    exact (ht i).trans (multiplier b w U hU i).symm)
  have tc : IsTraceClass (R * T) :=
    (AN10.TraceClass.estimates H ⟨T,eq.symm ▸ hu⟩ R 1).2.2.1
  refine ⟨tc,?_⟩
  convert! (diagonal_trace ℂ H _ tc ι b).2 using 1
  funext i
  change _ = ⟪b i, R (T (b i))⟫_ℂ
  rw [ht,map_smul,inner_smul_right]

omit [CompleteSpace H] in
private lemma indexSum (D J : End ℂ S) (j : S →ₗ[ℂ] H) (b : HilbertBasis ι ℂ H)
    (e : ι → ℝ) (φ : ι → S)
    (hi : Function.Injective j)
    (hs : ∀ s t, ⟪j s, j (D t)⟫_ℂ = ⟪j (D s), j t⟫_ℂ)
    (ho : ∀ s, D (J s) = -J (D s)) (hJ : ∀ s, J (J s) = s)
    (hb : ∀ i, j (φ i) = b i) (he : ∀ i, D (D (φ i)) = (e i : ℂ) • φ i)
    (hf : ∀ r, {i | e i = r}.Finite) :
    FiniteDimensional ℂ ↥(D.ker ⊓ End.eigenspace J 1) ∧
    FiniteDimensional ℂ ↥(D.ker ⊓ End.eigenspace J (-1)) ∧
    ∀ t : ℝ, ∀ z : ℂ, HasSum (fun i => (Real.exp (-t * e i) : ℂ) *
      ⟪b i, j (J (φ i))⟫_ℂ) z →
      (finrank ℂ ↥(D.ker ⊓ End.eigenspace J 1) : ℂ) -
      finrank ℂ ↥(D.ker ⊓ End.eigenspace J (-1)) = z := by
  have h := fun r => blockTrace D J j b e φ hi hs ho hb he r (hf r)
  have inst : FiniteDimensional ℂ (level D 0) := (h 0).1
  obtain ⟨fp,fn,eq⟩ := kernelTrace D J ho hJ (zeroLevel D j hi hs)
  refine ⟨fp,fn,fun t z hz => ?_⟩
  let f (r : ℝ) := (Real.exp (-t * r) : ℂ) * LinearMap.trace ℂ _ (grade D J ho r)
  have hfz : HasSum f z := by
    convert! hz.tsum_fiberwise e using 1
    funext r
    unfold f
    rw [← (h r).2,← tsum_mul_left]
    exact tsum_congr fun i => by rw [show e i = r from i.property]
  have hz' : HasSum f (f 0) := hasSum_single 0 fun r hr => by
    have inst' := (h r).1
    simp only [f,cancel D J ho r hr,mul_zero]
  simpa [f,eq] using hz'.unique hfz

omit [CompleteSpace H] in
/-- The absolute value of each graded diagonal is dominated by the
ungraded one. The latter has integral equal to its heat weight. -/
private lemma integrated [Countable ι] (μ : Volume g) (j : E.sections →ₗ[ℂ] H)
    (hj : Coordinates C μ j) (J : End ℂ E.sections)
    (hJ : ∀ f x, (J f).val x = G.gamma x (f.val x))
    (hint : ∀ s t : E.sections, Integrable (fun x => C.h.h x (s.val x) (t.val x)) μ.ν.μ)
    (b : HilbertBasis ι ℂ H) (φ : ι → E.sections) (hb : ∀ i, j (φ i) = b i)
    (w : ι → ℂ) (hw : Summable (fun i => ‖w i‖))
    (K : ∀ x : M, End ℂ (E.fiber x))
    (hk : ∀ x v (F : Module.Dual ℂ (E.fiber x)), HasSum
      (fun i => w i * C.h.h x v ((φ i).val x) * F ((φ i).val x)) (F (K x v)))
    (z : ℂ) (hz : HasSum (fun i => w i * ⟪b i, j (J (φ i))⟫_ℂ) z) :
    Integrable (fun x => supertrace G x (K x)) μ.ν.μ ∧
      z = ∫ x, supertrace G x (K x) ∂μ.ν.μ := by
  let u := fun i x => C.h.h x ((J (φ i)).val x) ((φ i).val x)
  let v := fun i x => C.h.h x ((φ i).val x) ((φ i).val x)
  have hi (i) : Integrable (u i) μ.ν.μ := hint _ _
  have hv (i) : Integrable (v i) μ.ν.μ := hint _ _
  have hu (i) : ∫ x, u i x ∂μ.ν.μ = ⟪b i, j (J (φ i))⟫_ℂ := by
    simpa only [Sobolev.l2Pair,Measure.restrict_univ,hb] using (hj.2.2 (J (φ i)) (φ i)).symm
  have hv1 (i) : ∫ x, (v i x).re ∂μ.ν.μ = 1 := by
    have h : ∫ x, v i x ∂μ.ν.μ = 1 := by
      simpa [v,Sobolev.l2Pair,hb,inner_self_eq_norm_sq_to_K,b.orthonormal.norm_eq_one]
        using (hj.2.2 (φ i) (φ i)).symm
    simpa [h] using integral_re (hv i)
  have hs : Summable (fun i => ∫ x, ‖w i * u i x‖ ∂μ.ν.μ) := by
    refine Summable.of_nonneg_of_le (fun i => integral_nonneg fun x => norm_nonneg _) ?_ hw
    intro i
    simp only [norm_mul,integral_const_mul]
    apply mul_le_of_le_one_right (norm_nonneg _)
    rw [← hv1 i]
    apply integral_mono (hi i).norm (hv i).re
    intro x
    simp only [u,hJ,v]
    exact gradeBound G x _
  have he : (fun x => supertrace G x (K x)) = fun x => ∑' i, w i * u i x := by
    funext x
    simpa only [u,hJ] using (diagonalExpansion G φ w x (K x) (hk x)).tsum_eq.symm
  rw [he]
  have hiw (i) := (hi i).const_mul (w i)
  refine ⟨integrableSeries hiw hs,hz.unique ?_⟩
  simpa only [integral_const_mul,hu] using hasSum_integral_of_summable_integral_norm hiw hs

private theorem constructPositive (square : Specs.IndexGeometry.GEO12.CompatibleDirac.square) :
    positive := by
  intro M g E C hd
  obtain ⟨V,hv,h⟩ := square C
  have hs := fun U ho s hu => (h U ho s hu).2.1
  let A : Data E := ⟨C.closed,hd,g,C.h,C.D,C.unitary,V,hs,hv⟩
  have eq (s : E.sections) : L A s.val = dirac C (dirac C s.val) :=
    funext fun x => (h _ isOpen_univ _ s.property).2.2 x (Set.mem_univ x) |>.1.symm
  refine ⟨V,hs,hv,eq,?_⟩
  intro μ P H _ _ _ Q
  obtain ⟨⟨a,ha⟩,hb⟩ := exists_basis A
  obtain ⟨ι,hι,b,e,φ,hdg,hr,hfin,hest⟩ := hb μ P Q
  obtain ⟨W⟩ := exists_resolution Q P
  have est := hest a ha
  obtain ⟨T,ht⟩ := dynamics b e est.1 (est.2.1 (M.dim+1) (by omega))
  have rep (f : E.sections) : Represents A μ f.val (Q.dist (W.j f)).val :=
    smoothRep f ((W.regular f _).mpr rfl)
  have hφ (i) : W.j (φ i) = b i := (W.regular _ _).mp (hr i).1.2.2
  have dj : DenseRange W.j := by
    apply (basisDense b).mono
    change (Submodule.span ℂ (Set.range b) : Set H) ⊆ (W.j.range : Set H)
    exact Submodule.span_le.mpr (by rintro _ ⟨i,rfl⟩; exact ⟨φ i,hφ i⟩)
  refine ⟨W.j,T,seriesKernel e A est,⟨W.inj,dj,fun f v => Q.inner _ _ _ _ (rep f) (rep v)⟩,
    ⟨ι,hι,b,e,φ,fun i => ⟨hφ i,(eq _).symm.trans (hr i).2⟩,
      fun r => (hfin r).subset (fun i hi => le_of_eq hi),?_⟩,
    ⟨ι,b,e,hdg,fun t h => (ht.1 t h).2⟩,
    Heat.C03_01.action b e W hdg (fun i => (hr i).1) ha est ht,rep⟩
  intro t ht'
  refine ⟨?_,multiplier b _ _ (ht.1 t ht'.le).2,?_⟩
  · simpa only [Complex.norm_of_nonneg (Real.exp_pos _).le] using
      (ht.2.2.2.2 t ht').2.1.summable.norm
  · intro x y v F
    simpa only [term,LinearMap.smul_apply,LinearMap.smulRight_apply,map_smul,smul_eq_mul,
      mul_assoc] using! kernelWeak e A est ht' x y v F

private lemma formula_of_spectral (μ : Volume g) (j : E.sections →ₗ[ℂ] H)
    (hj : Coordinates C μ j) (T : ℝ → H →L[ℂ] H) (K : Kernel E) (h : Spectral C j T K)
    (D J : End ℂ E.sections) (R : H →L[ℂ] H)
    (hD : ∀ s, (D s).val = dirac C s.val)
    (hJ : ∀ f x, (J f).val x = G.gamma x (f.val x))
    (hr : ∀ f, R (j f) = j (J f))
    (hs : ∀ s t, ⟪j s, j (D t)⟫_ℂ = ⟪j (D s), j t⟫_ℂ)
    (ho : ∀ s, D (J s) = -J (D s)) (hsq : ∀ s, J (J s) = s)
    (hint : ∀ s t : E.sections, Integrable (fun x => C.h.h x (s.val x) (t.val x)) μ.ν.μ) :
    Formula G μ j T K := by
  obtain ⟨ι,hι,b,e,φ,hφ,hf,hk⟩ := h
  have hb (i) := (hφ i).1
  have he (i) : D (D (φ i)) = (e i : ℂ) • φ i := by
    apply Subtype.ext
    rw [hD,hD]
    exact (hφ i).2
  obtain ⟨fp,fn,index⟩ := indexSum D J j b e φ hj.1 hs ho hsq hb he hf
  refine ⟨D,J,R,hD,hJ,hr,fp,fn,fun t ht => ?_⟩
  obtain ⟨hw,htb,hk'⟩ := hk t ht
  let w (i) : ℂ := Real.exp (-t * e i)
  have hn : Summable fun i => ‖w i‖ := by
    simpa only [w,Complex.norm_of_nonneg (Real.exp_pos _).le] using hw
  obtain ⟨tc,htr⟩ := operatorTrace b w (T t) R hn htb
  have hh : HasSum (fun i => w i * ⟪b i,j (J (φ i))⟫_ℂ) (trace (R * T t)) := by
    simpa only [← hr,hb] using htr
  obtain ⟨hi,ht'⟩ := integrated G μ j hj J hJ hint b φ hb w hn (fun x => K t x x)
    (fun x => hk' x x) _ hh
  refine ⟨tc,hi,?_,ht'⟩
  push_cast
  exact index t _ hh

section Fredholm
open C05_02 ExpandedFA.Fredholm
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X]

omit [CompleteSpace H] in
/-- Compare a chiral block in the graph domain with its smooth kernel
by identifying their images in the common L² space. -/
private lemma blockDimension (D J : End ℂ E.sections) (j : E.sections →ₗ[ℂ] H)
    (hj : Function.Injective j) (I L : X →L[ℂ] H) (R : H →L[ℂ] H)
    (hi : Function.Injective I) (hr : ∀ f, R (j f) = j (J f))
    (hg : ∀ s, (∃ x, I x = j s ∧ L x = 0) ↔ D s = 0)
    (z w : ℂ) (P : domain I R z →L[ℂ] part R w)
    (hp : ∀ x, (P x).val = L x.val)
    (hs : ∀ x : P.ker, ∃ s, j s = I x.val.val) :
    finrank ℂ P.ker = finrank ℂ (nullSpace D J z) := by
  let A := I.toLinearMap.comp ((domain I R z).subtype.comp P.ker.subtype)
  let B := j.comp (nullSpace D J z).subtype
  have ha : Function.Injective A := fun x y h =>
    Subtype.ext (Subtype.ext (hi h))
  have hb : Function.Injective B := fun x y h => Subtype.ext (hj h)
  rw [← LinearMap.finrank_range_of_inj ha,← LinearMap.finrank_range_of_inj hb]
  suffices A.range = B.range by rw [this]
  have mem (x : X) : x ∈ domain I R z ↔ R (I x) = z • I x := by
    change I x ∈ part R z ↔ _
    simp [part,sub_eq_zero]
  ext u
  constructor
  · rintro ⟨x,rfl⟩
    obtain ⟨s,he⟩ := hs x
    have hx : L x.val.val = 0 := by
      rw [← hp,show P x.val = 0 from x.property]
      rfl
    refine ⟨⟨s,(hg s).mp ⟨_,he.symm,hx⟩,End.mem_eigenspace_iff.mpr (hj ?_)⟩,he⟩
    rw [← hr,map_smul,he,(mem _).mp x.val.property]
  · rintro ⟨s,rfl⟩
    obtain ⟨x,hx,hl⟩ := (hg s.val).mpr s.property.1
    have hm : x ∈ domain I R z := (mem _).mpr (by
      rw [hx,hr,(End.mem_eigenspace_iff (f := J) (μ := z)).mp s.property.2,map_smul])
    exact ⟨⟨⟨x,hm⟩,Subtype.ext ((hp ⟨x,hm⟩).trans hl)⟩,hx⟩

/-- Specialization to the graph and the Fredholm witness supplied by C05.02.
The graph closure here is taken in L² × L². -/
theorem Formula.fredholm {μ : Volume g} {j : E.sections →ₗ[ℂ] H}
    {T : ℝ → H →L[ℂ] H} {K : Kernel E} (h : Formula G μ j T K)
    (hj : Coordinates C μ j) (D : End ℂ E.sections) (hD : ∀ f, (D f).val = dirac C f.val)
    (I L : X →L[ℂ] H) (hi : Function.Injective I)
    (hg : closure (Set.range (fun f => (j f,j (D f)))) =
      {p : H × H | ∃ x, I x = p.1 ∧ L x = p.2})
    (graded : Graded G j I L) :
    ∃ (R : H →L[ℂ] H) (P : domain I R 1 →L[ℂ] part R (-1)) (hf : IsFredholm P),
      (∀ s, R (j s) = j ⟨fun x => G.gamma x (s.val x),G.smooth _ isOpen_univ _ s.property⟩) ∧
      (∀ x, (P x).val = L x.val) ∧
      ∀ t, 0 < t → (fredholmIndex P hf : ℂ) = trace (R * T t) ∧
        trace (R * T t) = ∫ x, supertrace G x (K t x x) ∂μ.ν.μ := by
  obtain ⟨D',J,R',hd,hJ,hr',_,_,ht⟩ := h
  have eq : D' = D := LinearMap.ext fun s => Subtype.ext ((hd s).trans (hD s).symm)
  subst D'
  obtain ⟨R,hr,P,N,hp,hn,hps,hns,_,hf,hidx⟩ := graded
  have hrj (f) : R (j f) = j (J f) := (hr f).trans
    (congrArg j (Subtype.ext (funext fun x => (hJ f x).symm)))
  have eqR : R' = R := by
    apply ContinuousLinearMap.ext
    intro u
    exact hj.2.1.induction_on (p := fun u => R' u = R u) u
      (isClosed_eq R'.continuous R.continuous) (fun f => (hr' f).trans (hrj f).symm)
  subst R'
  have ker (s) : (∃ x, I x = j s ∧ L x = 0) ↔ D s = 0 := by
    have mem : (j s,j (D s)) ∈ closure (Set.range (fun f => (j f,j (D f)))) :=
      subset_closure ⟨s,rfl⟩
    rw [hg] at mem
    obtain ⟨x,hx,hl⟩ := mem
    change I x = j s at hx
    change L x = j (D s) at hl
    constructor
    · rintro ⟨y,hy,hly⟩
      have eq := hi (hy.trans hx.symm)
      subst y
      exact hj.1 (hl.symm.trans (hly.trans (map_zero j).symm))
    · intro h
      exact ⟨x,hx,by rw [hl,h,map_zero]⟩
  have dim := blockDimension D J j hj.1 I L R hi hrj ker
  rw [dim _ _ P hp (fun x => (hps x).imp fun _ h => h.2),
    dim _ _ N hn (fun x => (hns x).imp fun _ h => h.2)] at hidx
  refine ⟨R,P,hf,hr,hp,fun t h => ?_⟩
  rw [hidx]
  exact (ht t h).2.2
end Fredholm
omit [CompleteSpace H] in
/-- On a closed zero-manifold the spectral kernel integrates against
sections as the identity, including when the basis is empty. -/
theorem Spectral.zeroAction (hd : M.dim = 0) (μ : Volume g) (hv : C05_02.Volume g μ.ν)
    {j : E.sections →ₗ[ℂ] H} (hj : Coordinates C μ j)
    {T : ℝ → H →L[ℂ] H} {K : Kernel E} (h : Spectral C j T K)
    (t : ℝ) (ht : 0 < t) (f : E.sections) (x : M) (F : Dual ℂ (E.fiber x)) :
    Integrable (fun y => F (K t x y (f.val y))) μ.ν.μ ∧
      F (f.val x) = ∫ y, F (K t x y (f.val y)) ∂μ.ν.μ := by
  classical
  obtain ⟨ι,hι,b,e,φ,hφ,hf,hk⟩ := h
  have : IsEmpty (Fin M.dim) := by rw [hd]; infer_instance
  have he (i) : e i = 0 := by
    have hne : φ i ≠ 0 := by
      intro hz
      have hzero := (hφ i).1
      rw [hz,map_zero] at hzero
      exact b.orthonormal.ne_zero i hzero.symm
    have hz : (e i : ℂ) • φ i = 0 := by
      apply Subtype.ext
      change (e i : ℂ) • (φ i).val = 0
      rw [← (hφ i).2]
      funext y
      simp [dirac,Spin.contraction]
    exact Complex.ofReal_eq_zero.mp ((smul_eq_zero.mp hz).resolve_right hne)
  have : Finite ι := Set.finite_univ_iff.mp ((hf 0).subset fun i _ => he i)
  let : Fintype ι := Fintype.ofFinite _
  have eq : (fun y => F (K t x y (f.val y))) =
      fun y => ∑ i, C.h.h y (f.val y) ((φ i).val y) * F ((φ i).val x) := by
    funext y
    simpa [tsum_fintype,he] using ((hk t ht).2.2 x y (f.val y) F).tsum_eq.symm
  rw [eq]
  have hint (i) : Integrable (fun y => C.h.h y (f.val y) ((φ i).val y) *
      F ((φ i).val x)) μ.ν.μ := (C05_02.pairInt C μ.ν hv f (φ i)).mul_const _
  refine ⟨integrable_finsetSum _ (fun i _ => hint i),?_⟩
  have hc (i) : ∫ y, C.h.h y (f.val y) ((φ i).val y) ∂μ.ν.μ = b.repr (j f) i := by
    simpa only [Sobolev.l2Pair,Measure.restrict_univ,(hφ i).1,b.repr_apply_apply] using
      (hj.2.2 f (φ i)).symm
  have expand : f = ∑ i, b.repr (j f) i • φ i := by
    apply hj.1
    rw [map_sum]
    simp only [map_smul,fun i => (hφ i).1]
    simpa [tsum_fintype] using (b.hasSum_repr (j f)).tsum_eq.symm
  rw [integral_finsetSum _ (fun i _ => hint i)]
  simp only [integral_mul_const,hc]
  exact (congrArg (fun s : E.sections => F (s.val x)) expand).trans (by
    simp [Finset.sum_apply])


theorem positiveKernel : positive := constructPositive Support.CompatibleDirac.square

theorem mckeanSinger : result := by
  intro M g E C G _ μ hv H _ _ _ j hj T K hk
  obtain ⟨R,hr,_⟩ := C05_02.extendGamma μ.ν G j hj.2.1 hj.2.2
  refine formula_of_spectral G μ j hj T K hk (C05_02.op C).act (C05_02.gamma G) R
    (fun _ => rfl) (fun _ _ => rfl) hr ?_ (C05_02.anti G) (C05_02.gamma_sq G)
    (C05_02.pairInt C μ.ν hv)
  intro s t
  rw [hj.2.2,hj.2.2]
  exact C05_02.symmetric C μ.ν hv t s

end IndexGeometry.GEO12.C05_05
