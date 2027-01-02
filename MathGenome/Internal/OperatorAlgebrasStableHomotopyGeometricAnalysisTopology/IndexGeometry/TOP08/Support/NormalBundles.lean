import Mathlib.Geometry.Manifold.VectorBundle.LocalFrame
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.NormalBundles
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.Collars
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.Complement

noncomputable section
open IndexGeometry.GEO12 IndexGeometry.TOP05 IndexGeometry.TOP05.BordismSpec
open JointTopology JointTopology.Bundles Bundle Set
open scoped Manifold ContDiff
namespace IndexGeometry.TOP08.NormalBundles
open NormalSpec

abbrev Oriented.{u} := @NormalSpec.Oriented.{u}
abbrev StableIso.{u} := @NormalSpec.StableIso.{u}
abbrev Identification.{u} := @NormalSpec.Identification.{u}
abbrev normal := @NormalSpec.normal

theorem collar : collarType := fun _ _ _ _ => Collars.collar_normal

theorem even : evenType := by
  refine ⟨fun r n => ⟨r+n+n,by omega,⟨r+n,by omega⟩⟩,?_,?_⟩
  · rintro k l ⟨a,ha⟩ ⟨b,hb⟩ h
    exact ⟨b-a+(b-a),⟨b-a,rfl⟩,by omega⟩
  · intro k n hk
    exact ⟨(hk.mul_right n).neg_one_pow, (hk.mul_right (n-1)).neg_one_pow⟩

variable {M : Manifold} {d e : ℕ} {Y : Type} [TopologicalSpace Y]

lemma split (D : Y → Submodule ℝ (V d))
    (h : Projection.Subbundle (VBundle.trivial ℝ Y d) D) : Splitting D := by
  have hex (x : Y) : ∃ B, Complement.OrthogonalOnto B (D x) := by
    obtain ⟨U,_,hx,B,hB⟩ := Complement.localProjection D h x
    exact ⟨_,hB ⟨x,hx⟩⟩
  choose P hp using hex
  have hc : Continuous P := by
    apply continuous_iff_continuousAt.mpr
    intro x
    obtain ⟨U,ho,hx,B,hB⟩ := Complement.localProjection D h x
    apply ContinuousOn.continuousAt _ (ho.mem_nhds hx)
    rw [continuousOn_iff_continuous_domRestrict]
    exact B.continuous.congr fun y => Complement.unique (hB y) (hp y.val)
  have s := Complement.splits ⟨P,hc⟩ (fun x => (hp x).1)
  have he : (fun x => LinearMap.ker (P x).mulVecLin) = (fun x => perp (D x)) :=
    funext fun x => Submodule.ext (hp x).2.2
  change Projection.Splits (VBundle.trivial ℝ Y d) (fun x => (P x).mulVecLin) at s
  unfold Projection.Splits at s
  refine ⟨h,he ▸ s.2.1,fun x => ?_⟩
  have hh : IsCompl (LinearMap.range (P x).mulVecLin) (LinearMap.ker (P x).mulVecLin) := s.2.2 x
  rw [(hp x).2.1, show LinearMap.ker (P x).mulVecLin = perp (D x) from congrFun he x] at hh
  exact hh

lemma tangentFamily (p : Y → M) (cp : Continuous p)
    (j : ∀ y, Tangent M (p y) →ₗ[ℝ] V d) (hj : ∀ y, Function.Injective (j y))
    (cj : ∀ (U : Set Y) (s : ∀ y, Tangent M (p y)),
      ContinuousOn (fun y => (⟨p y,s y⟩ : TangentBundle M.model M)) U →
      ContinuousOn (fun y => j y (s y)) U) :
    Splitting (fun y => LinearMap.range (j y)) := by
  apply split
  intro x
  let t := trivializationAt (V M.dim) (TangentSpace M.model) (p x)
  let U := p ⁻¹' t.baseSet
  let b := Pi.basisFun ℝ (Fin M.dim)
  let s := fun i y => t.symm (p y) (b i)
  refine ⟨U,M.dim,fun i y => j y (s i y),t.open_baseSet.preimage cp,
    FiberBundle.mem_baseSet_trivializationAt (V M.dim) (TangentSpace M.model) (p x),?_,?_⟩
  · intro i
    have cs : ContinuousOn (fun y => (⟨p y,s i y⟩ : TangentBundle M.model M)) U :=
      t.continuousOn_symm.comp (cp.prodMk continuous_const).continuousOn
        (fun _ hy => ⟨hy,trivial⟩)
    exact (Trivial.homeomorphProd Y (V d)).symm.continuous.comp_continuousOn
      (continuousOn_id.prodMk (cj U (s i) cs))
  · intro y hy
    let c := b.map (t.continuousLinearEquivAt ℝ (p y) hy).symm.toLinearEquiv
    have eq : (fun i => j y (s i y)) = (j y) ∘ c := by
      funext i
      change j y (t.symm (p y) (b i)) =
        j y ((t.continuousLinearEquivAt ℝ (p y) hy).symm (b i))
      rw [Trivialization.symm_continuousLinearEquivAt_eq,Trivialization.symmL_apply _ hy]
    rw [eq]
    refine ⟨c.linearIndependent.map' _ (LinearMap.ker_eq_bot.mpr (hj y)),?_⟩
    change Submodule.span ℝ (Set.range ((j y) ∘ c)) = LinearMap.range (j y)
    rw [Set.range_comp, ← Submodule.map_span, c.span_eq, Submodule.map_top]

lemma derivCont {u : M → V d} (h : Embedded M u) (p : Y → M)
    (U : Set Y) (s : ∀ y, Tangent M (p y))
    (hs : ContinuousOn (fun y => (⟨p y,s y⟩ : TangentBundle M.model M)) U) :
    ContinuousOn (fun y => derivative M u (p y) (s y)) U :=
  ((tangentBundleModelSpaceHomeomorph 𝓘(ℝ,V d)).continuous.snd.comp
    (h.1.continuous_tangentMap (by simp))).comp_continuousOn hs

lemma embedding (M : Manifold) [CompactSpace M] : ∃ d, ∃ u : M → V d, Embedded M u := by
  obtain ⟨d,u,h,e,i⟩ := GEO12.Support.existsEuclideanEmbedding M
  let L := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d => ℝ)
  have c : ContMDiff 𝓘(ℝ,CollarSpec.E d) 𝓘(ℝ,V d) ∞ L := L.toContinuousLinearMap.contMDiff
  refine ⟨d,L ∘ u,c.comp h,L.toHomeomorph.isEmbedding.comp e.isEmbedding,?_⟩
  intro x
  rw [mfderiv_comp x (c.mdifferentiable (by simp) _) (h.mdifferentiable (by simp) _),
    mfderiv_eq_fderiv]
  have eq : fderiv ℝ L (u x) = L.toContinuousLinearMap :=
    L.toContinuousLinearMap.hasFDerivAt.fderiv
  rw [eq]
  exact L.injective.comp (i x)

theorem ambient : ambientType := by
  intro M _
  refine ⟨embedding M,?_⟩
  intro d u h
  have hs := tangentFamily (M := M) id continuous_id (derivative M u) h.2.2 (derivCont h id)
  refine ⟨hs,fun x => ?_⟩
  let l := LinearEquiv.ofInjective (derivative M u x) (h.2.2 x)
  exact ⟨(l.prodCongr (LinearEquiv.refl ℝ _)).trans
    (Submodule.prodEquivOfIsCompl _ _ (hs.2.2 x)),fun _ _ => rfl⟩

def join : (V d × V e) →ₗ[ℝ] V (d+e) where
  toFun z := Fin.append z.1 z.2
  map_add' a b := by
    funext i
    cases i using Fin.addCases <;> simp
  map_smul' r a := by
    funext i
    cases i using Fin.addCases <;> simp

lemma join_inj : Function.Injective (join (d := d) (e := e)) := by
  intro a b h
  change Fin.append a.1 a.2 = Fin.append b.1 b.2 at h
  exact Prod.ext (funext fun i => by simpa using congrFun h (Fin.castAdd e i))
    (funext fun i => by simpa using congrFun h (Fin.natAdd d i))

def turning (u : M → V d) (v : M → V e) (p : M × Time) :
    Tangent M p.1 →ₗ[ℝ] V (d+e) :=
  join.comp ((Real.cos (Real.pi*p.2.val/2) • derivative M u p.1).prod
    (Real.sin (Real.pi*p.2.val/2) • derivative M v p.1))

lemma turn_inj {u : M → V d} {v : M → V e} (hu : Embedded M u) (hv : Embedded M v)
    (p : M × Time) : Function.Injective (turning u v p) := by
  intro a b h
  let z := Real.pi*p.2.val/2
  have eq := join_inj h
  by_cases hc : Real.cos z = 0
  · have hs : Real.sin z ≠ 0 := by
      intro hs
      have := Real.sin_sq_add_cos_sq z
      simp [hc,hs] at this
    exact hv.2.2 p.1 (smul_right_injective _ hs (congrArg Prod.snd eq))
  exact hu.2.2 p.1 (smul_right_injective _ hc (congrArg Prod.fst eq))

lemma pairing_append (a c : V d) (b f : V e) :
    Frames.pairing (Fin.append a b) (Fin.append c f) =
      Frames.pairing a c + Frames.pairing b f := by
  unfold Frames.pairing
  rw [Fin.sum_univ_add]
  simp

lemma test {Z : Type} [AddCommGroup Z] [Module ℝ Z] (j : Z →ₗ[ℝ] V d) (z : V d) :
    z ∈ perp (LinearMap.range j) ↔ ∀ a, Frames.pairing (j a) z = 0 := by
  constructor
  · exact fun h a => h _ ⟨a,rfl⟩
  · rintro h _ ⟨a,rfl⟩
    exact h a

lemma post {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {f : M → Z} (h : ContMDiff M.model 𝓘(ℝ,Z) ∞ f) (L : Z →L[ℝ] W)
    (x : M) (a : Tangent M x) :
    mfderiv M.model 𝓘(ℝ,W) (L ∘ f) x a = L (mfderiv M.model 𝓘(ℝ,Z) f x a) := by
  rw [mfderiv_comp x (L.contMDiff.mdifferentiable (n := ∞) (by simp) _)
    (h.mdifferentiable (by simp) _),mfderiv_eq_fderiv,L.hasFDerivAt.fderiv]
  rfl

theorem rotate_derivative [CompactSpace M] {u : M → V d} {v : M → V e}
    (hu : Embedded M u) (hv : Embedded M v) (t : Time) :
    Embedded M (rotateEmbedding u v t) ∧
    ∀ x, derivative M (rotateEmbedding u v t) x = turning u v (x,t) := by
  let z := Real.pi*t.val/2
  let L : V d × V e →L[ℝ] V (d+e) := (join.comp
    ((Real.cos z • LinearMap.fst ℝ (V d) (V e)).prod
      (Real.sin z • LinearMap.snd ℝ (V d) (V e)))).toContinuousLinearMap
  have h := hu.1.prodMk_space hv.1
  have c : ContMDiff M.model 𝓘(ℝ,V (d+e)) ∞ (rotateEmbedding u v t) :=
    L.contMDiff.comp h
  have hd (x : M) : derivative M (rotateEmbedding u v t) x = turning u v (x,t) := by
    apply LinearMap.ext
    intro a
    refine (post h L x a).trans ?_
    change L _ = L (derivative M u x a, derivative M v x a)
    apply congrArg L
    apply Prod.ext
    · exact (post h (ContinuousLinearMap.fst ℝ _ _) x a).symm
    · exact (post h (ContinuousLinearMap.snd ℝ _ _) x a).symm
  refine ⟨⟨c,(c.continuous.isClosedEmbedding ?_).isEmbedding,?_⟩,hd⟩
  · intro x y hxy
    have eq := join_inj (d := d) (e := e)
      (a₁ := (Real.cos z • u x,Real.sin z • v x))
      (a₂ := (Real.cos z • u y,Real.sin z • v y)) hxy
    by_cases hc : Real.cos z = 0
    · have hs : Real.sin z ≠ 0 := by
        intro hs
        have := Real.sin_sq_add_cos_sq z
        simp [hc,hs] at this
      exact hv.2.1.injective (smul_right_injective _ hs (congrArg Prod.snd eq))
    exact hu.2.1.injective (smul_right_injective _ hc (congrArg Prod.fst eq))
  · intro x
    change Function.Injective (derivative M (rotateEmbedding u v t) x)
    rw [hd]
    exact turn_inj hu hv _

theorem independence : independenceType := by
  intro M _ d e u v hu hv
  refine ⟨fun p => LinearMap.range (turning u v p),
    tangentFamily (M := M) Prod.fst continuous_fst (turning u v) (turn_inj hu hv) ?_,
    fun t => (rotate_derivative hu hv t).1,fun p => by
      rw [(rotate_derivative hu hv p.2).2 p.1],
    fun _ => rfl,?_,?_⟩
  · intro U s hs
    have c : Continuous (fun p : M × Time => Real.pi*p.2.val/2) := by fun_prop
    exact join.continuous_of_finiteDimensional.comp_continuousOn
      (((Real.continuous_cos.comp c).continuousOn.smul (derivCont hu Prod.fst U s hs)).prodMk
        ((Real.continuous_sin.comp c).continuousOn.smul (derivCont hv Prod.fst U s hs)))
  · intro p
    rw [← (LinearEquiv.ofInjective _ (turn_inj hu hv p)).finrank_eq]
    change Module.finrank ℝ (V M.dim) = M.dim
    simp [V]
  · intro x a b
    unfold NormalSpec.normal
    rw [test,test,test,test]
    change ( (∀ z, Frames.pairing (Fin.append
        (Real.cos (Real.pi*0/2) • derivative M u x z)
        (Real.sin (Real.pi*0/2) • derivative M v x z)) (Fin.append a b) = 0) ↔ _) ∧
      ((∀ z, Frames.pairing (Fin.append
        (Real.cos (Real.pi*1/2) • derivative M u x z)
        (Real.sin (Real.pi*1/2) • derivative M v x z)) (Fin.append a b) = 0) ↔ _)
    simp only [pairing_append]
    simp [Frames.pairing]


theorem padding : paddingType := by
  intro M _ d u hu j
  let L : V d →L[ℝ] V (d+j) :=
    (join.comp (LinearMap.inl ℝ (V d) (V j))).toContinuousLinearMap
  have inj : Function.Injective L := by
    intro a b h
    exact congrArg Prod.fst (show (a,(0 : V j)) = (b,0) from join_inj h)
  have c : ContMDiff M.model 𝓘(ℝ,V (d+j)) ∞ (L ∘ u) := L.contMDiff.comp hu.1
  refine ⟨⟨c,(c.continuous.isClosedEmbedding (inj.comp hu.2.1.injective)).isEmbedding,?_⟩,?_⟩
  · intro x a b hab
    apply hu.2.2 x
    apply inj
    rw [← post hu.1 L x a,← post hu.1 L x b]
    exact hab
  · intro x a b
    unfold NormalSpec.normal
    rw [test,test]
    apply forall_congr'
    intro z
    have eq : derivative M (L ∘ u) x z =
        Fin.append (derivative M u x z) (0 : V j) := post hu.1 L x z
    change Frames.pairing (derivative M (L ∘ u) x z) (Fin.append a b) = 0 ↔ _
    rw [eq,pairing_append]
    simp [Frames.pairing]

/-- Two rotations with the same terminal embedding compare the usual
right-padded representatives without any permutation of oriented coordinates.
The extra block may be arbitrarily large and even. -/
theorem commonEndpoint [CompactSpace M] {u v : M → V d}
    (hu : Embedded M u) (hv : Embedded M v) (lower : ℕ) :
    ∃ j : ℕ, lower ≤ j ∧ Even j ∧
      ∃ f g : Time → M → V (d+j),
        (∀ t, Embedded M (f t) ∧ Embedded M (g t)) ∧
        Splitting (fun p : M × Time => LinearMap.range (derivative M (f p.2) p.1)) ∧
        Splitting (fun p : M × Time => LinearMap.range (derivative M (g p.2) p.1)) ∧
        (∀ x, f 0 x = Fin.append (u x) (0 : V j)) ∧
        (∀ x, g 0 x = Fin.append (v x) (0 : V j)) ∧ f 1 = g 1 := by
  obtain ⟨k,hk,he⟩ := even.1 d lower
  let w := fun x => Fin.append (v x) (0 : V k)
  have hw : Embedded M w := (padding M d v hv k).1
  obtain ⟨D,s,h,a,_⟩ := independence M _ _ u w hu hw
  obtain ⟨D',s',h',a',_⟩ := independence M _ _ v w hv hw
  refine ⟨d+k,by omega,he,rotateEmbedding u w,rotateEmbedding v w,
    fun t => ⟨h t,h' t⟩,funext a ▸ s,funext a' ▸ s',?_,?_,?_⟩
  · simp [rotateEmbedding]
  · simp [rotateEmbedding]
  · funext x
    simp [rotateEmbedding]


lemma pol_mul {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) :
    polarity (a*b) = polarity a * polarity b := by
  rcases ha.lt_or_gt with h|h <;> rcases hb.lt_or_gt with k|k
  · simp [polarity,h.not_gt,k.not_gt,mul_pos_of_neg_of_neg h k]
  · simp [polarity,h.not_gt,k,(mul_neg_of_neg_of_pos h k).not_gt]
  · simp [polarity,h,k.not_gt,(mul_neg_of_pos_of_neg h k).not_gt]
  · simp [polarity,h,k,mul_pos h k]

theorem orientedCollar : orientedCollarType := by
  intro d A ε t n he ha ht
  have hd : (outward A ε).det = (-1 : ℝ)^d * ε * A.det := by
    rw [Matrix.det_succ_column_zero,Fin.sum_univ_castSucc]
    have eq : (outward A ε).submatrix (Fin.last d).succAbove Fin.succ = A := by
      ext i j
      simp [Matrix.submatrix_apply,outward]
    rw [eq]
    simp [outward]
  refine ⟨hd,?_⟩
  rw [hd,pol_mul (by rcases he with rfl|rfl <;> simp) ha,← ht]
  have hs : (-1 : ℝ)^d = 1 ∨ (-1 : ℝ)^d = -1 := by
    rcases Nat.even_or_odd d with h|h
    · exact Or.inl h.neg_one_pow
    · exact Or.inr h.neg_one_pow
  rcases he with rfl|rfl <;> rcases hs with h|h <;> simp [h,polarity]

theorem orientedPadding : orientedPaddingType := by
  constructor
  · intro d e A B ha hb
    have eq : (padded A B).submatrix finSumFinEquiv finSumFinEquiv =
        Matrix.fromBlocks A 0 0 B := by
      ext i j
      cases i <;> cases j <;> simp [Matrix.submatrix_apply,padded]
    rw [← Matrix.det_submatrix_equiv_self finSumFinEquiv,eq,
      Matrix.det_fromBlocks_zero₂₁,pol_mul ha hb]
  · intro M _ d u hu j x a
    let L : V d →L[ℝ] V (d+j) :=
      (join.comp (LinearMap.inl ℝ (V d) (V j))).toContinuousLinearMap
    exact post hu.1 L x a

open Module

lemma nz {Z : Type} [AddCommGroup Z] [Module ℝ Z] (a b : Basis (Fin d) ℝ Z) :
    (a.toMatrix b).det ≠ 0 := by
  have ht := congrArg Matrix.det (a.toMatrix_mul_toMatrix_flip b)
  rw [Matrix.det_mul,Matrix.det_one] at ht
  exact left_ne_zero_of_mul (ht ▸ one_ne_zero : (a.toMatrix b).det * (b.toMatrix a).det ≠ 0)

section
variable {r : ℕ} {x : M} (h : d = M.dim + r) (L : Tangent M x →ₗ[ℝ] V d)
    (E : (Tangent M x × perp (LinearMap.range L)) ≃ₗ[ℝ] V d)
    (he : ∀ a b, E (a,b) = L a + b.val)
    (a b : Frame M x) (c f : Basis (Fin r) ℝ (perp (LinearMap.range L)))

include he in
lemma ord_eq : ordered h L a c = (Pi.basisFun ℝ (Fin d)).toMatrix
    (((a.prod c).map E).reindex (finSumFinEquiv.trans (finCongr h.symm))) := by
  subst d
  ext i j
  cases j using Fin.addCases <;>
    simp [ordered,Basis.toMatrix_apply,he]

include he in
lemma ord_nz : (ordered h L a c).det ≠ 0 := by
  rw [ord_eq h L E he]
  exact nz _ _

include he in
lemma ord_change : (ordered h L b f).det =
    (ordered h L a c).det * ((a.toMatrix b).det * (c.toMatrix f).det) := by
  rw [ord_eq h L E he,ord_eq h L E he]
  let w := finSumFinEquiv.trans (finCongr h.symm)
  let A := ((a.prod c).map E).reindex w
  let B := ((b.prod f).map E).reindex w
  have eq : (A.toMatrix B).submatrix w w =
      Matrix.fromBlocks (a.toMatrix b) 0 0 (c.toMatrix f) := by
    ext i j
    cases i <;> cases j <;>
      simp [A,B,Matrix.submatrix_apply,Basis.toMatrix_apply]
  rw [← Basis.toMatrix_mul_toMatrix (Pi.basisFun ℝ (Fin d)) A B, Matrix.det_mul,
    ← Matrix.det_submatrix_equiv_self w (A.toMatrix B),eq,Matrix.det_fromBlocks_zero₂₁]
end

lemma smoothFrame (x : M) : ∃ (U : Set M) (b : ∀ y, Frame M y),
    IsOpen U ∧ x ∈ U ∧ FrameOn M U b := by
  classical
  let t := trivializationAt (V M.dim) (TangentSpace M.model) x
  let a := Pi.basisFun ℝ (Fin M.dim)
  let b : ∀ y, Frame M y := fun y => if h : y ∈ t.baseSet then t.basisAt a h else a
  refine ⟨t.baseSet,b,t.open_baseSet,FiberBundle.mem_baseSet_trivializationAt _ _ _,?_⟩
  intro i
  apply (t.contMDiffOn_localFrame_baseSet (I := M.model) ∞ a i).congr
  intro y hy
  simp [b,hy]

lemma pol_cont {z : ℝ} (h : z ≠ 0) : ContinuousAt polarity z := by
  rcases h.lt_or_gt with h|h
  · exact (continuousAt_const (y := (-1 : ℝ))).congr
      ((eventually_lt_nhds h).mono fun y hy => (ite_eq_right (not_lt.mpr (le_of_lt hy)) : polarity y = -1).symm)
  · exact (continuousAt_const (y := (1 : ℝ))).congr
      ((eventually_gt_nhds h).mono fun y hy => (ite_eq_left hy : polarity y = 1).symm)

lemma family (o : Orientation M) (p : Y → M) (cp : Continuous p)
    (L : ∀ y, Tangent M (p y) →ₗ[ℝ] V d)
    (eqv : ∀ y, ∃ E : (Tangent M (p y) × perp (LinearMap.range (L y))) ≃ₗ[ℝ] V d,
      ∀ a b, E (a,b) = L y a + b.val)
    (cl : ∀ U b, FrameOn M U b → ∀ i,
      ContinuousOn (fun y => L y (b (p y) i)) (p ⁻¹' U)) :
    Induced o p L := by
  intro r h B
  choose E he using eqv
  let a : ∀ y, Frame M (p y) := fun _ => Pi.basisFun ℝ _
  let s := fun y (c : B y) => o.sign (p y) (a y) * polarity (ordered h (L y) (a y) c).det
  have unit (y) (b : Frame M (p y)) : o.sign (p y) b * o.sign (p y) b = 1 := by
    rw [← sq,← sq_abs,o.unit,one_pow]
  have tf (y) (b : Frame M (p y)) (c : B y) :
      o.sign (p y) b * s y c = polarity (ordered h (L y) b c).det := by
    unfold s
    rw [ord_change h (L y) (E y) (he y) (a y) b c c,Basis.toMatrix_self,Matrix.det_one,
      mul_one,pol_mul (ord_nz h _ _ (he y) _ _) (nz _ _),o.change _ (a y) b]
    change (polarity _ * _) * (_ * _) = _
    rw [mul_assoc,← mul_assoc (o.sign _ _),unit,one_mul,mul_comm]
  refine ⟨s,?_,tf,?_,?_⟩
  · intro y c
    simp only [s,abs_mul,o.unit,one_mul,polarity]
    split <;> simp
  · intro y c f
    unfold s
    rw [ord_change h (L y) (E y) (he y) (a y) (a y) c f,Basis.toMatrix_self,
      Matrix.det_one,one_mul,pol_mul (ord_nz h _ _ (he y) _ _) (nz _ _)]
    ac_rfl
  intro Z _ q cq c cc
  apply continuous_iff_continuousAt.mpr
  intro z
  obtain ⟨U,b,ho,hz,hb⟩ := smoothFrame (M := M) (p (q z))
  let W := (p ∘ q) ⁻¹' U
  apply ContinuousOn.continuousAt _ ((ho.preimage (cp.comp cq)).mem_nhds hz)
  rw [continuousOn_iff_continuous_domRestrict]
  let A := fun w : W => ordered h (L (q w.val)) (b (p (q w.val))) (c w.val)
  have ca : Continuous A := by
    apply continuous_matrix
    intro i j
    unfold A ordered
    generalize Fin.cast h j = k
    cases k using Fin.addCases with
    | left k =>
      simp only [Fin.append_left]
      exact (continuous_apply i).comp ((cl U b hb k).comp_continuous
        (cq.comp continuous_subtype_val) (fun w => w.property))
    | right k =>
      simp only [Fin.append_right]
      exact (continuous_apply i).comp ((cc k).comp continuous_subtype_val)
  have cd : Continuous fun w => polarity (A w).det :=
    continuous_iff_continuousAt.mpr fun w =>
      (pol_cont (show (A w).det ≠ 0 from ord_nz h _ _ (he (q w.val)) _ _)).comp (f := fun v => (A v).det) ca.matrix_det.continuousAt
  have co := (o.continuous U ho b hb).comp_continuous
    ((cp.comp cq).comp (continuous_subtype_val (p := fun z => z ∈ W))) (fun w => w.property)
  apply (co.mul cd).congr
  intro w
  change o.sign _ _ * polarity (ordered _ _ _ _).det = s _ _
  simp only [Function.comp_apply]
  rw [← tf,← mul_assoc,unit,one_mul]

theorem induced : inducedType := by
  intro M _ o d u hu
  constructor
  · apply family o id continuous_id _ (((ambient M).2 d u hu).2)
    intro U b hb i
    exact derivCont hu id U (fun x => b x i) (hb i).continuousOn
  intro e v hv
  apply family o Prod.fst continuous_fst _
    (fun p => ((ambient M).2 _ _ (rotate_derivative hu hv p.2).1).2 p.1)
  intro U b hb i
  simp_rw [fun (p : M × Time) => (rotate_derivative hu hv p.2).2 p.1]
  have hs := (hb i).continuousOn.comp continuous_fst.continuousOn
    (show Set.MapsTo (Prod.fst : M × Time → M) (Prod.fst ⁻¹' U) U from fun _ h => h)
  have c : Continuous (fun p : M × Time => Real.pi*p.2.val/2) := by fun_prop
  exact join.continuous_of_finiteDimensional.comp_continuousOn
    (((Real.continuous_cos.comp c).continuousOn.smul
      (derivCont hu Prod.fst _ (fun p => b p.1 i) hs)).prodMk
     ((Real.continuous_sin.comp c).continuousOn.smul
      (derivCont hv Prod.fst _ (fun p => b p.1 i) hs)))

theorem commonOrientation : commonOrientationType := by
  intro M _ o d u v hu hv lower
  obtain ⟨k,hk,he⟩ := even.1 d lower
  let w := fun x => Fin.append (v x) (0 : V k)
  have hw : Embedded M w := (padding M d v hv k).1
  obtain ⟨D,s,h,a,_⟩ := independence M _ _ u w hu hw
  obtain ⟨D',s',h',a',_⟩ := independence M _ _ v w hv hw
  refine ⟨d+k,by omega,he,rotateEmbedding u w,rotateEmbedding v w,
    fun t => ⟨h t,h' t⟩,?_,?_,?_,?_⟩
  · intro f hf
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hf
    rcases hf with rfl|rfl
    · exact ⟨funext a ▸ s,(induced M o d u hu).2 _ w hw⟩
    · exact ⟨funext a' ▸ s',(induced M o d v hv).2 _ w hw⟩
  all_goals funext x; simp [rotateEmbedding]


/-- At a right-padded endpoint, the tangent-first tests for the two
normal frames force identical normal signs. This includes the two
initial ends of commonOrientation. -/
lemma endpoint [CompactSpace M] {u : M → V d} (hu : Embedded M u)
    {r : ℕ} (h : d = M.dim + r) (j : ℕ) (x : M) (o : Orientation M)
    (b : Frame M x) (c : Basis (Fin r) ℝ (normal M u x))
    (C : Basis (Fin (r+j)) ℝ (normal M (fun y => Fin.append (u y) (0 : V j)) x))
    (hc : (fun i => (C i).val) = Fin.append
      (fun i => Fin.append (c i).val (0 : V j))
      (fun i => Fin.append (0 : V d) (fun l => (1 : Square j) l i)))
    (s t : ℝ)
    (hs : o.sign x b * s = polarity (ordered h (derivative M u x) b c).det)
    (ht : o.sign x b * t = polarity (ordered (by omega)
      (derivative M (fun y => Fin.append (u y) (0 : V j)) x) b C).det) :
    t = s := by
  subst d
  obtain ⟨E,he⟩ := ((ambient M).2 _ u hu).2 x
  let A := ordered rfl (derivative M u x) b c
  have ha : A.det ≠ 0 := ord_nz rfl _ _ he b c
  have eq : ordered (Nat.add_assoc ..)
      (derivative M (fun y => Fin.append (u y) (0 : V j)) x) b C =
      padded A (1 : Square j) := by
    have block : (fun k => Fin.append (fun l => A l k) (0 : V j)) =
        Fin.append (fun i => Fin.append (derivative M u x (b i)) (0 : V j))
          (fun i => Fin.append (c i).val (0 : V j)) := by
      funext k
      cases k using Fin.addCases <;> simp [A,ordered]
    ext l k
    unfold padded ordered
    rw [block,Fin.append_assoc,hc]
    simp only [orientedPadding.2 M _ u hu,Function.comp_apply]
  apply mul_left_cancel₀ (show o.sign x b ≠ 0 by
    intro hz
    have := o.unit x b
    simp [hz] at this)
  rw [ht,hs,eq,orientedPadding.1 _ _ _ _ ha (by simp)]
  simp [polarity,A]

end IndexGeometry.TOP08.NormalBundles
