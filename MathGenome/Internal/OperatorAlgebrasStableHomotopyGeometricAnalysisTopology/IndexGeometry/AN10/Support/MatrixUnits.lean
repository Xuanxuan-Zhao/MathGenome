import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.Support.MatrixUnits
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.AN10.C06.Comparison
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.AN10.Support.HilbertTensor

noncomputable section
namespace IndexGeometry.AN10.MatrixUnits
open Star.Spec Projections.Spec HilbertTensor Filter Topology
open scoped InnerProductSpace Classical
open IndexGeometry.AN10.C06 IndexGeometry.AN10.OrthogonalSum IndexGeometry.AN10.MonotoneNets
open private supports minimalCorner from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.AN10.C06.ProjectionDefinition
open private projStar diffUnder residualOrth from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.AN10.C06.Comparison
open private joinLimit from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.AN10.Support.OrthogonalSum
open private pointwise from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.AN10.Support.MonotoneNets
universe u
variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {M : StarSubalgebra ℂ (Operator H)} {e p : Operator H} {I : Type u}
set_option backward.isDefEq.respectTransparency false

private lemma below (hm : Projections.Spec.isFactor H M) (he : Projections.Spec.isMinimal H M e)
    (hp : isProjection H M p) (hn : p ≠ 0) :
    ∃ q, subprojection H M q p ∧ Projections.Spec.equivalent H M e q := by
  rcases C06.factorComparison H M hm e p he.1 hp with h | ⟨r,hr,a⟩
  · exact h
  rcases he.2.2 r hr with h | h
  · obtain ⟨_,_,v,_,b,c⟩ := a
    have hz : star v = 0 := star_mul_self_eq_zero.mp (by rw [star_star,c,h])
    have hv : v = 0 := star_eq_zero.mp hz
    exact (hn (by rw [← b,hv,mul_zero])).elim
  · rw [h] at a
    exact ⟨p,⟨hp,hp,Set.Subset.rfl⟩,(C06.projectionLaws H M).2.1 p e a⟩

private def good (M : StarSubalgebra ℂ (Operator H)) (e : Operator H)
    (S : Set (Operator H)) : Prop :=
  (∀ p ∈ S, Projections.Spec.equivalent H M e p) ∧ S.Pairwise (fun p q => p * q = 0)

private lemma family (hm : Projections.Spec.isFactor H M) (he : Projections.Spec.isMinimal H M e) :
    ∃ (I : Type u) (P : I → Operator H), (∀ i, Projections.Spec.equivalent H M e (P i)) ∧
      Pairwise (fun i j => P i * P j = 0) ∧ ∀ x : H, HasSum (fun i => P i x) x := by
  have ex : ∃ S, Maximal (good M e) S := by
    apply zorn_subset {S | good M e S}
    intro c hc chain
    refine ⟨⋃₀ c, ⟨?_,?_⟩, fun _ => Set.subset_sUnion_of_mem⟩
    · rintro p ⟨s,hs,hp⟩
      exact (hc hs).1 p hp
    · rintro p ⟨s,hs,hp⟩ q ⟨t,ht,hq⟩ ne
      obtain rfl | h := eq_or_ne s t
      · exact (hc hs).2 hp hq ne
      rcases chain hs ht h with a | a
      · exact (hc ht).2 (a hp) hq ne
      · exact (hc hs).2 hp (a hq) ne
  obtain ⟨S,hs⟩ := ex
  let P : S → Operator H := Subtype.val
  have eqv (i : S) := hs.1.1 _ i.property
  have hp (i : S) : isProjection H M (P i) := (eqv i).2.1
  have ho : Pairwise (fun i j => P i * P j = 0) :=
    fun i j h => hs.1.2 i.property j.property (fun a => h (Subtype.ext a))
  refine ⟨S,P,eqv,ho,?_⟩
  have mem (i : S) := (hp i).1
  have pr (i : S) := projStar (hp i)
  obtain ⟨Q,_,_,lim⟩ := MonotoneNets.orthogonalSum H M hm.1 S P mem pr ho
  obtain ⟨hq,_,le,_⟩ := joinLimit hm.1 mem pr ho lim
  have top : Q = 1 := by
    by_contra ne
    have sub : subprojection H M Q 1 :=
      ⟨hq, ⟨M.one_mem,star_one _,one_mul _⟩,fun x _ => ⟨x,rfl⟩⟩
    obtain ⟨r,hr,er⟩ := below hm he (diffUnder sub).1 (sub_ne_zero.mpr (Ne.symm ne))
    have orth (i : S) := residualOrth sub (le i) hr
    have g : good M e (insert r S) := by
      constructor
      · rintro p (rfl|h)
        · exact er
        · exact hs.1.1 p h
      · rintro a (rfl|ha) b (rfl|hb) h
        · exact (h rfl).elim
        · exact (orth ⟨b,hb⟩).2
        · exact (orth ⟨a,ha⟩).1
        · exact hs.1.2 ha hb h
    have memr : r ∈ S := hs.2 g (Set.subset_insert _ _) (Set.mem_insert _ _)
    have rz : r = 0 := hr.1.2.2.symm.trans (orth ⟨r,memr⟩).1
    obtain ⟨_,_,w,_,a,b⟩ := er
    have hz : star w = 0 := star_mul_self_eq_zero.mp (by rw [star_star,b,rz])
    exact he.2.1 (by rw [← a,hz,zero_mul])
  subst Q
  intro x
  change Tendsto (fun s : Finset S => ∑ i ∈ s, P i x) atTop (𝓝 x)
  simpa only [sum_apply,one_apply_eq_self] using pointwise.mp lim x


private abbrev R (e : Operator H) := LinearMap.range e.toLinearMap

private lemma fixed (he : isProjection H M e) (a : R e) : e a = a := by
  obtain ⟨_,x,rfl⟩ := a
  exact DFunLike.congr_fun he.2.2 x

private lemma adj (v : Operator H) (a b : H) :
    ⟪v a,b⟫_ℂ = ⟪a,star v b⟫_ℂ :=
  (ContinuousLinearMap.adjoint_inner_right v a b).symm

variable {v : I → Operator H}

private lemma rangeStar (he : isProjection H M e) (hi : ∀ i, star (v i) * v i = e)
    (i : I) (x : H) : star (v i) x ∈ R e := by
  refine ⟨star (v i) x,?_⟩
  have h : e * star (v i) = star (v i) := by
    simpa only [star_mul,he.2.1] using congrArg star (supports he (hi i))
  exact DFunLike.congr_fun h x

private lemma unitary [CompleteSpace (R e)] (he : isProjection H M e)
    (hi : ∀ i, star (v i) * v i = e)
    (ho : Pairwise (fun i j => (v i * star (v i)) * (v j * star (v j)) = 0))
    (hs : ∀ x : H, HasSum (fun i => (v i * star (v i)) x) x) :
    ∃ U : Tensor (Scalar I) (R e) ≃ₗᵢ[ℂ] H,
      ∀ i (y : R e), U (simple (delta i) y) = v i y := by
  let V (i : I) : R e →ₗᵢ[ℂ] H :=
    { toLinearMap := (v i).toLinearMap.comp (R e).subtype
      norm_map' := by
        intro y
        change ‖v i y‖ = ‖(y : H)‖
        have h : star (v i) (v i y) = y := (DFunLike.congr_fun (hi i) (y : H)).trans (fixed he y)
        rw [norm_eq_sqrt_re_inner (𝕜 := ℂ),adj,h,← norm_eq_sqrt_re_inner] }
  have left (i : I) : (v i * star (v i)) * v i = v i := by
    rw [mul_assoc,hi,supports he (hi i)]
  have orth : OrthogonalFamily ℂ (fun _ : I => R e) V := by
    intro i j h a b
    have z : star (v i) * v j = 0 := by
      have l : star (v i) * (v i * star (v i)) = star (v i) := by
        simpa only [star_mul,star_star] using congrArg star (left i)
      calc
        _ = (star (v i) * (v i * star (v i))) * ((v j * star (v j)) * v j) := by rw [l,left]
        _ = 0 := by rw [mul_assoc,← mul_assoc (v i * _),ho h,zero_mul,mul_zero]
    change ⟪v i a,v j b⟫_ℂ = 0
    rw [adj,show star (v i) (v j b) = 0 from DFunLike.congr_fun z (b : H),inner_zero_right]
  let W := orth.linearIsometry
  have onto : Function.Surjective W := by
    intro x
    apply W.isometry.isClosedEmbedding.isClosed_range.mem_of_tendsto (hs x)
    refine Eventually.of_forall fun s => ⟨∑ i ∈ s, lp.single 2 i
      (⟨star (v i) x,rangeStar he hi i x⟩ : R e),?_⟩
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ => orth.linearIsometry_apply_single _
  obtain ⟨T,ht⟩ := identification I (R e)
  refine ⟨T.trans (LinearIsometryEquiv.ofSurjective W onto),fun i y => ?_⟩
  change W (T _) = _
  rw [ht]
  exact orth.linearIsometry_apply_single y

private def transport (U : Tensor (Scalar I) (R e) ≃ₗᵢ[ℂ] H) (X : Operator (Scalar I)) :
    Operator H :=
  U.toContinuousLinearEquiv.toContinuousLinearMap.comp
    ((amp (R e) X).comp U.symm.toContinuousLinearEquiv.toContinuousLinearMap)

private lemma transport_apply (U : Tensor (Scalar I) (R e) ≃ₗᵢ[ℂ] H)
    (X : Operator (Scalar I)) (z) : transport U X (U z) = U (amp (R e) X z) := by
  change U (amp (R e) X (U.symm (U z))) = _
  rw [U.symm_apply_apply]

private lemma entries (he : isProjection H M e) (hi : ∀ i, star (v i) * v i = e)
    (U : Tensor (Scalar I) (R e) ≃ₗᵢ[ℂ] H)
    (hu : ∀ i (y : R e), U (simple (delta i) y) = v i y)
    (X : Operator (Scalar I)) (i j : I) :
    star (v i) * transport U X * v j = ⟪delta i,X (delta j)⟫_ℂ • e := by
  have h (k : I) (x : H) :
      v k x = U (simple (delta k) (⟨e x,x,rfl⟩ : R e)) := by
    rw [hu]
    exact (DFunLike.congr_fun (supports he (hi k)) x).symm
  apply ContinuousLinearMap.ext
  intro b
  apply ext_inner_left ℂ
  intro a
  change ⟪a,star (v i) (transport U X (v j b))⟫_ℂ = ⟪a,⟪delta i,X (delta j)⟫_ℂ • e b⟫_ℂ
  rw [← adj,h i,h j,transport_apply,amp_simple,U.inner_map_map,productInner,inner_smul_right]
  congr 1
  change ⟪e a,e b⟫_ℂ = ⟪a,e b⟫_ℂ
  rw [adj,he.2.1,show e (e b) = e b from DFunLike.congr_fun he.2.2 b]

private lemma entries_ext (hs : ∀ x : H, HasSum (fun i => (v i * star (v i)) x) x)
    {A B : Operator H} (h : ∀ i j, star (v i) * A * v j = star (v i) * B * v j) :
    A = B := by
  apply ContinuousLinearMap.ext
  intro x
  apply (A.hasSum (hs x)).unique
  convert B.hasSum (hs x) using 1
  funext j
  apply (hs _).unique
  convert hs (B ((v j * star (v j)) x)) using 1
  funext i
  exact congrArg (v i) (DFunLike.congr_fun (h i j) (star (v j) x))


private lemma sumMem (hm : C05.Spec.isVonNeumann H M)
    (F : I → Operator H) (A : Operator H) (hf : ∀ i, F i ∈ M)
    (h : ∀ x, HasSum (fun i => F i x) (A x)) : A ∈ M := by
  let S (s : Finset I) := ∑ i ∈ s, F i
  have hw : Tendsto S atTop (@nhds _ (C05.Spec.wot H) A) := by
    unfold C05.Spec.wot
    rw [nhds_induced, tendsto_comap_iff, tendsto_pi_nhds]
    intro p
    have t : Tendsto (fun s : Finset I => S s p.1) atTop (𝓝 (A p.1)) := by
      simp only [S,sum_apply]
      exact h p.1
    exact tendsto_const_nhds.inner t
  exact @IsClosed.mem_of_tendsto _ (C05.Spec.wot H) _ A (M : Set (Operator H)) S atTop _
    hm hw (Eventually.of_forall fun _ => M.sum_mem fun i _ => hf i)

private lemma back (hm : C05.Spec.isVonNeumann H M) (hv : ∀ i, v i ∈ M)
    (hs : ∀ x : H, HasSum (fun i => (v i * star (v i)) x) x)
    (A : Operator H) (h : ∀ i j, star (v i) * A * v j ∈ M) : A ∈ M := by
  apply sumMem hm (fun j => A * (v j * star (v j))) A _ (fun x => A.hasSum (hs x))
  intro j
  apply sumMem hm (fun i => (v i * star (v i)) * (A * (v j * star (v j)))) _
    _ (fun x => hs _)
  intro i
  have hh : v i * ((star (v i) * A * v j) * star (v j)) ∈ M := M.mul_mem (hv i) (M.mul_mem (h i j) (M.star_mem' (hv j)))
  simpa only [mul_assoc] using hh

private lemma forward (hm : C05.Spec.isVonNeumann H M)
    (he : Projections.Spec.isMinimal H M e)
    (hv : ∀ i, v i ∈ M) (hi : ∀ i, star (v i) * v i = e)
    (hs : ∀ x : H, HasSum (fun i => (v i * star (v i)) x) x)
    (U : Tensor (Scalar I) (R e) ≃ₗᵢ[ℂ] H)
    (hu : ∀ i (y : R e), U (simple (delta i) y) = v i y)
    (A : Operator H) (ha : A ∈ M) :
    ∃ X : Operator (Scalar I), A = transport U X := by
  have ex : ∃ a, e a ≠ 0 := by
    by_contra! h
    exact he.2.1 (ContinuousLinearMap.ext h)
  obtain ⟨a,ha'⟩ := ex
  let y : R e := ⟨e a,a,rfl⟩
  have hy : ⟪(y : H),(y : H)⟫_ℂ ≠ 0 := inner_self_ne_zero.mpr ha'
  let T : Scalar I →L[ℂ] H := U.toContinuousLinearEquiv.toContinuousLinearMap.comp
    (simpleLeft y)
  have ht (i : I) : T (delta i) = v i y := hu i y
  let X : Operator (Scalar I) := (⟪(y : H),(y : H)⟫_ℂ)⁻¹ •
    (ContinuousLinearMap.adjoint T).comp (A.comp T)
  refine ⟨X,entries_ext hs fun i j => ?_⟩
  have l : e * star (v i) = star (v i) := by
    simpa only [star_mul,he.1.2.1] using congrArg star (supports he.1 (hi i))
  have h : star (v i) * A * v j ∈ Projections.corner H M e := by
    refine ⟨M.mul_mem (M.mul_mem (M.star_mem' (hv i)) ha) (hv j),?_⟩
    rw [← mul_assoc e,← mul_assoc e,l,mul_assoc _ (v j),supports he.1 (hi j)]
  rw [minimalCorner hm he] at h
  obtain ⟨c,hc⟩ := h
  have coeff : ⟪delta i,X (delta j)⟫_ℂ = c := by
    change ⟪delta i,(⟪(y : H),(y : H)⟫_ℂ)⁻¹ •
      (ContinuousLinearMap.adjoint T) (A (T (delta j)))⟫_ℂ = c
    have b : star (v i) (A (v j y)) = c • (y : H) := by
      exact (DFunLike.congr_fun hc.symm (y : H)).trans (congrArg (c • ·) (fixed he.1 y))
    rw [inner_smul_right,ContinuousLinearMap.adjoint_inner_right,ht,ht,adj (v i),b,
      inner_smul_right,mul_comm c,inv_mul_cancel_left₀ hy]
  rw [entries he.1 hi U hu,coeff]
  exact hc.symm

theorem model : Spec.model.{u} := by
  intro H _ _ _ M hm e he
  have : CompleteSpace (R e) :=
    (ContinuousLinearMap.IsIdempotentElem.isClosed_range (p := e) he.1.2.2).completeSpace_coe
  obtain ⟨I,P,hp,ho,hs⟩ := family hm he
  choose v hv hi hf using fun i => (hp i).2.2
  have orth : Pairwise (fun i j => (v i * star (v i)) * (v j * star (v j)) = 0) := by
    intro i j h
    rw [hf,hf,ho h]
  have sum : ∀ x : H, HasSum (fun i => (v i * star (v i)) x) x := by
    simp_rw [hf]
    exact hs
  obtain ⟨U,hu⟩ := unitary he.1 hi orth sum
  refine ⟨I,v,U,fun i => ⟨hv i,hi i,by rw [hf]; exact (hp i).2.1⟩,orth,sum,hu,?_⟩
  intro A
  constructor
  · intro ha
    obtain ⟨X,rfl⟩ := forward hm.1 he hv hi sum U hu A ha
    exact ⟨X,transport_apply U X⟩
  · rintro ⟨X,h⟩
    have eq : A = transport U X := by
      apply ContinuousLinearMap.ext
      intro x
      obtain ⟨z,rfl⟩ := U.surjective x
      exact (h z).trans (transport_apply U X z).symm
    rw [eq]
    apply back hm.1 hv sum
    intro i j
    rw [entries he.1 hi U hu]
    exact M.smul_mem he.1.1 _

end IndexGeometry.AN10.MatrixUnits
