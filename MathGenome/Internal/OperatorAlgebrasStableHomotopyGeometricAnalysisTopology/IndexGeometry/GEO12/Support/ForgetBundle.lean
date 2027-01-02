import Mathlib.Geometry.Manifold.Algebra.Structures
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.ForgetBundle

noncomputable section
open JointTopology IndexGeometry.TOP05 IndexGeometry.TOP05.PlaneBundle Bundle
open scoped TensorProduct Manifold ContDiff Topology
namespace IndexGeometry.GEO12.Forget.Proof
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
variable {M N : Manifold} {K : Type} [RCLike K]
  {B : Type} [TopologicalSpace B] {E H : SmoothBundle M K}
  {V W : PlaneBundle K M}

abbrev stratum (E : SmoothBundle M K) (n : ℕ) :=
  Level (ContinuousMap.const M E.rank) n

def core (E : SmoothBundle M K) :
    VectorBundleCore K (stratum E E.rank) (Vec E) M where
  baseSet a := Subtype.val ⁻¹' E.patch a
  isOpen_baseSet a := (E.opened a).preimage continuous_subtype_val
  indexAt := Subtype.val
  mem_baseSet_at x := E.covers x.val
  coordChange a b x := (change E a b x.val).toContinuousLinearEquiv.toContinuousLinearMap
  continuousOn_coordChange a b := by
    rw [continuousOn_clm_apply]
    intro v
    apply continuousOn_pi.mpr
    intro i
    exact (ContMDiffOn.continuousOn (E.transition b a v i)).comp
      continuous_subtype_val.continuousOn (fun _ h => ⟨h.2,h.1⟩)
  coordChange_self a x _ v := (E.coord a x.val).apply_symm_apply v
  coordChange_comp a b c x _ v := by
    change E.coord c x.val ((E.coord b x.val).symm
      (E.coord b x.val ((E.coord a x.val).symm v))) = _
    rw [LinearEquiv.symm_apply_apply]
    rfl

def piece (E : SmoothBundle M K) : VBundle K (stratum E E.rank) where
  F := Vec E
  E := (core E).Fiber
  addE := fun _ => inferInstanceAs (IsTopologicalAddGroup (Vec E))
  smulE := fun _ => inferInstanceAs (ContinuousSMul K (Vec E))

def parts (E : SmoothBundle M K) (n : ℕ) : VBundle K (stratum E n) :=
  if h : E.rank = n then h ▸ piece E else VBundle.trivial K _ n

def forget (E : SmoothBundle M K) : PlaneBundle K M where
  rank := ContinuousMap.const M E.rank
  part := parts E
  dimension n := by
    unfold parts
    split
    · subst n
      change Module.finrank K (Fin E.rank → K) = _
      simp
    · change Module.finrank K (Fin n → K) = _
      simp

def canonical (E : SmoothBundle M K) : Underlying E (forget E) := by
  refine ⟨E.rank, fun _ => rfl, ?_⟩
  change Charts E (parts E E.rank) (fun x => ⟨x,rfl⟩)
  rw [parts, dite_eq_left rfl]
  refine ⟨LinearEquiv.refl _ _, fun _ _ h => h, ?_⟩
  intro a b x ha hb v
  exact (core E).trivializationAt_coordChange_eq
    (b₀ := ⟨a,rfl⟩) (b₁ := ⟨b,rfl⟩) (b := ⟨x,rfl⟩) ⟨ha,hb⟩ v

theorem existsUnderlying : Forget.existsUnderlying := by
  intro M K _ E
  exact ⟨forget E,⟨canonical E⟩⟩

variable {D G : VBundle K B} {g : M → B}

lemma rebase {A : Type} [TopologicalSpace A] (c : Charts E D g)
    (f : C(A,B)) (j : M → A) (hj : ∀ x, f (j x) = g x) :
    Nonempty (Charts E (D.pullback f) j) := by
  have eq : g = fun x => f (j x) := (funext hj).symm
  subst g
  refine ⟨c.model, fun a x => c.domain a x, ?_⟩
  intro a b x ha hb v
  rw [Trivialization.coordChangeL_apply' _ _ (by exact ⟨c.domain _ _ ha,c.domain _ _ hb⟩)]
  have h := c.law a b x ha hb v
  rw [Trivialization.coordChangeL_apply _ _ ⟨c.domain _ _ ha,c.domain _ _ hb⟩] at h
  exact h

theorem pullbacks : Forget.pullbacks := by
  rintro M N K _ E V ⟨n,l,c⟩ f hf
  let F : C(N,M) := ⟨f,ContMDiff.continuous hf⟩
  let j : C(Level (V.rank.comp F) n, Level V.rank n) :=
    ⟨fun x => ⟨f x.val,x.property⟩, (F.continuous.comp continuous_subtype_val).subtype_mk _⟩
  have d : Charts (E.pullback f hf) (V.part n) (fun x => ⟨f x,l (f x)⟩) :=
    ⟨c.model, fun a x => c.domain (f a) (f x), fun a b x => c.law (f a) (f b) (f x)⟩
  exact ⟨n, fun x => l (f x), (rebase d j (fun x => ⟨x,l (f x)⟩) (fun _ => rfl)).some⟩

lemma assembleCharts {I : Type} [TopologicalSpace I] [DiscreteTopology I]
    (f : C(M,I)) (P : ∀ i, VBundle K (Level f i)) (i : I) (l : ∀ x, f x = i)
    (c : Charts E (P i) (fun x => ⟨x,l x⟩)) :
    Nonempty (Underlying E (Assembly.assemble f P)) := by
  let n := (P i).rank
  have r (x : M) : (Assembly.outputRank f P) x = n := congrArg (fun j => (P j).rank) (l x)
  let t (a : M) : Assembly.Index f P n := ⟨i,⟨⟨a,l a⟩,rfl⟩⟩
  have eq (a : M) : (Assembly.core f P n).indexAt ⟨a,r a⟩ = t a := by
    have aux (j k : I) (h : j = k) (u : f a = j) (v : f a = k) (s : (P j).rank = n) (w : (P k).rank = n) :
        (⟨⟨a,u⟩,s⟩ : {_z : Level f j // (P j).rank = n}) ≍ (⟨⟨a,v⟩,w⟩ : {_z : Level f k // (P k).rank = n}) := by subst k; rfl
    apply Sigma.ext (l a)
    exact aux _ _ (l a) rfl (l a) (r a) rfl
  refine ⟨n,r,c.model.trans (coordinates (P i) n rfl).toLinearEquiv, ?_, ?_⟩
  · intro a x h
    change (⟨x,r x⟩ : Assembly.Base f P n) ∈
      Assembly.domain f P n ((Assembly.core f P n).indexAt ⟨a,r a⟩)
    rw [eq]
    exact ⟨l x,c.domain a x h⟩
  · intro a b x ha hb v
    have mem (y : M) (hy : x ∈ E.patch y) :
        (⟨x,r x⟩ : Assembly.Base f P n) ∈
        Assembly.domain f P n ((Assembly.core f P n).indexAt ⟨y,r y⟩) := by
      rw [eq]
      exact ⟨l x,c.domain y x hy⟩
    refine ((Assembly.core f P n).trivializationAt_coordChange_eq
      (b₀ := ⟨a,r a⟩) (b₁ := ⟨b,r b⟩) (b := ⟨x,r x⟩)
      ⟨mem a ha,mem b hb⟩ _).trans ?_
    rw [eq,eq]
    let u (y : M) : {_z : Level f i // (P i).rank = n} := ⟨⟨y,l y⟩,rfl⟩
    rw [show (Assembly.core f P n).coordChange (t a) (t b) ⟨x,r x⟩ = _ from
      Assembly.same f P n (u a) (u b) ⟨x,r x⟩ (l x)]
    let q := coordinates (P i) n rfl
    change q ((chart (P i) ⟨a,l a⟩).coordChangeL K (chart (P i) ⟨b,l b⟩)
      ⟨x,l x⟩ (q.symm (q (c.model v)))) = q (c.model _)
    rw [ContinuousLinearEquiv.symm_apply_apply,c.law a b x ha hb]

section Calculus
variable {U : Set M} {ι : Type} [Fintype ι] {A : Type} [AddCommGroup A] [Module K A]

lemma smoothEval (f : M → ι → K) (hf : ∀ i, ScalarOn M U (fun x => f x i))
    (p : M → (ι → K) →ₗ[K] K) (hp : ∀ v, ScalarOn M U (fun x => p x v)) :
    ScalarOn M U (fun x => p x (f x)) := by
  classical
  let b := Pi.basisFun K ι
  have eq : (fun x => p x (f x)) = fun x => ∑ i, f x i * p x (b i) := by
    funext x
    have h := congrArg (p x) (b.sum_repr (f x))
    simpa [b,map_sum] using h.symm
  rw [eq]
  exact contMDiffOn_finsetSum fun i _ => ((ContinuousLinearMap.mul ℝ K).contMDiff.comp_contMDiffOn (hf i)).clm_apply (hp (b i))

lemma smoothTest (e : A →ₗ[K] (ι → K)) (he : Function.Injective e)
    (f : M → A) (hf : ∀ i, ScalarOn M U (fun x => e (f x) i)) (p : A →ₗ[K] K) :
    ScalarOn M U (fun x => p (f x)) := by
  obtain ⟨r,hr⟩ := e.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr he)
  have h := smoothEval (fun x => e (f x)) hf (fun _ => p.comp r) (fun _ => contMDiffOn_const)
  have eq (x : M) : r (e (f x)) = f x := DFunLike.congr_fun hr (f x)
  simpa only [LinearMap.comp_apply,eq] using h

lemma smoothChange (a b : M) (ha : U ⊆ E.patch a) (hb : U ⊆ E.patch b)
    (f : M → Vec E) (hf : ∀ i, ScalarOn M U (fun x => f x i)) (i : Fin E.rank) :
    ScalarOn M U (fun x => change E a b x (f x) i) :=
  smoothEval f hf (fun x => (LinearMap.proj i).comp (change E a b x).toLinearMap)
    (fun v => ContMDiffOn.mono (E.transition b a v i) (fun _ hx => ⟨hb hx,ha hx⟩))

def matrix (E H : SmoothBundle M K) :
    (Vec E →ₗ[K] Vec H) →ₗ[K] (Fin E.rank × Fin H.rank → K) :=
  { toFun := fun v ij => v ((Pi.basisFun K _) ij.1) ij.2
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }

lemma matrix_inj : Function.Injective (matrix E H) := by
  intro f g h
  apply (Pi.basisFun K (Fin E.rank)).ext
  intro i
  funext j
  exact congrFun h (i,j)

lemma smoothHom (a b : M) (ha : U ⊆ E.patch a ∩ H.patch a)
    (hb : U ⊆ E.patch b ∩ H.patch b) (v : Vec E →ₗ[K] Vec H)
    (p : (Vec E →ₗ[K] Vec H) →ₗ[K] K) :
    ScalarOn M U (fun x =>
      p ((LinearEquiv.arrowCongr (change E a b x) (change H a b x)) v)) := by
  apply smoothTest (matrix E H) matrix_inj
  intro ij
  let w := (Pi.basisFun K (Fin E.rank)) ij.1
  refine smoothChange (E := H) a b (fun _ h => (ha h).2) (fun _ h => (hb h).2)
    (fun x => v (change E b a x w)) ?_ ij.2
  intro i
  exact smoothEval (fun x => change E b a x w)
    (fun j => ContMDiffOn.mono (E.transition a b w j)
      (fun _ h => ⟨(ha h).1,(hb h).1⟩))
    (fun _ => (LinearMap.proj i).comp v) (fun _ => contMDiffOn_const)
end Calculus

abbrev std (K A : Type) [RCLike K] [AddCommGroup A] [Module K A] [FiniteDimensional K A] :=
  (Module.finBasis K A).equivFun

lemma makeHom (c : Charts E D g) (d : Charts H G g) :
    ∃ S, Nonempty (HomData E H S) ∧ Nonempty (Charts S (D.hom G) g) := by
  let q := std K (Vec E →ₗ[K] Vec H)
  let S : SmoothBundle M K := {
    rank := Module.finrank K (Vec E →ₗ[K] Vec H)
    fiber x := E.fiber x →ₗ[K] H.fiber x
    patch a := E.patch a ∩ H.patch a
    opened a := (E.opened a).inter (H.opened a)
    covers a := ⟨E.covers a,H.covers a⟩
    coord a x := ((E.coord a x).arrowCongr (H.coord a x)).trans q
    transition a b v i := smoothHom b a (fun _ h => h.2) (fun _ h => h.1)
      (q.symm v) ((LinearMap.proj i).comp q.toLinearMap) }
  let m : Vec S ≃ₗ[K] (D.F →L[K] G.F) :=
    (q.symm.trans (c.model.arrowCongr d.model)).trans LinearMap.toContinuousLinearMap
  refine ⟨S, ⟨fun _ => LinearEquiv.refl _ _,q.symm,fun _ => rfl,?_⟩,
    ⟨m,fun a x h => ⟨c.domain a x h.1,d.domain a x h.2⟩,?_⟩⟩
  · intro a x v w
    exact DFunLike.congr_fun (q.symm_apply_apply
      (((E.coord a x).arrowCongr (H.coord a x)) v)) w
  intro a b x ha hb v
  have h₁ := c.domain a x ha.1
  have h₂ := d.domain a x ha.2
  have h₃ := c.domain b x hb.1
  have h₄ := d.domain b x hb.2
  rw [Trivialization.coordChangeL_apply _ _ (by exact ⟨⟨h₁,h₂⟩,h₃,h₄⟩)]
  refine (Pretrivialization.continuousLinearMapCoordChange_apply (RingHom.id K)
    (chart D (g a)) (chart D (g b)) (chart G (g a)) (chart G (g b))
    (g x) ⟨⟨h₁,h₂⟩,h₃,h₄⟩ (m v)).symm.trans ?_
  ext w
  obtain ⟨w,rfl⟩ := c.model.surjective w
  change (chart G (g a)).coordChangeL K (chart G (g b)) (g x)
    (d.model (q.symm v (c.model.symm ((chart D (g b)).coordChangeL K
      (chart D (g a)) (g x) (c.model w))))) =
    d.model (q.symm (q (((change E a b x).arrowCongr (change H a b x)) (q.symm v)))
      (c.model.symm (c.model w)))
  rw [c.law b a x hb.1 ha.1,LinearEquiv.symm_apply_apply,d.law a b x ha.2 hb.2,
    LinearEquiv.symm_apply_apply,LinearEquiv.symm_apply_apply]
  rfl

lemma makeScalar (K : Type) [RCLike K] (g : M → B) :
    ∃ L : SmoothBundle M K, Nonempty (ScalarData L) ∧
      Nonempty (Charts L (VBundle.scalar K B) g) := by
  let q := std K K
  let L : SmoothBundle M K := {
    rank := Module.finrank K K
    fiber _ := K
    patch _ := Set.univ
    opened _ := isOpen_univ
    covers _ := Set.mem_univ _
    coord _ _ := q
    transition _ _ _ _ := contMDiffOn_const }
  refine ⟨L,⟨fun _ => LinearEquiv.refl _ _,q.symm,fun _ => rfl,
    fun _ _ v => q.symm_apply_apply v⟩,⟨q.symm,fun _ _ _ => Set.mem_univ _,?_⟩⟩
  intro a b x ha hb v
  rw [Trivialization.coordChangeL_apply' _ _ (by exact ⟨Set.mem_univ _,Set.mem_univ _⟩)]
  change q.symm v = q.symm (q (q.symm v))
  rw [LinearEquiv.symm_apply_apply]

lemma smoothPair {U : Set M} (f : M → Vec E) (w : M → Vec H)
    (hf : ∀ i, ScalarOn M U (fun x => f x i)) (hw : ∀ i, ScalarOn M U (fun x => w x i))
    (p : Vec E × Vec H →ₗ[K] K) : ScalarOn M U (fun x => p (f x,w x)) := by
  have eq (x : M) : p (f x,w x) = p (f x,0) + p (0,w x) := by
    rw [← map_add]; simp
  simp_rw [eq]
  exact ContMDiffOn.add
    (smoothEval f hf (fun _ => p.comp (LinearMap.inl _ _ _)) (fun _ => contMDiffOn_const))
    (smoothEval w hw (fun _ => p.comp (LinearMap.inr _ _ _)) (fun _ => contMDiffOn_const))

lemma makeSum (c : Charts E D g) (d : Charts H G g) :
    ∃ S, Nonempty (SumData E H S) ∧ Nonempty (Charts S (D.sum G) g) := by
  let q := std K (Vec E × Vec H)
  let S : SmoothBundle M K := {
    rank := Module.finrank K (Vec E × Vec H)
    fiber x := E.fiber x × H.fiber x
    patch a := E.patch a ∩ H.patch a
    opened a := (E.opened a).inter (H.opened a)
    covers a := ⟨E.covers a,H.covers a⟩
    coord a x := ((E.coord a x).prodCongr (H.coord a x)).trans q
    transition a b v i := smoothPair (E := E) (H := H)
      (fun x => change E b a x (q.symm v).1) (fun x => change H b a x (q.symm v).2)
      (fun j => ContMDiffOn.mono (E.transition a b _ j) (fun _ h => ⟨h.1.1,h.2.1⟩))
      (fun j => ContMDiffOn.mono (H.transition a b _ j) (fun _ h => ⟨h.1.2,h.2.2⟩))
      ((LinearMap.proj i).comp q.toLinearMap) }
  let m := q.symm.trans (c.model.prodCongr d.model)
  refine ⟨S, ⟨fun _ => LinearEquiv.refl _ _,q.symm,fun _ => rfl,
    fun a x v => q.symm_apply_apply ((E.coord a x).prodCongr (H.coord a x) v)⟩,
    ⟨m,fun a x h => ⟨c.domain a x h.1,d.domain a x h.2⟩,?_⟩⟩
  intro a b x ha hb v
  have h := Trivialization.coordChangeL_prod K (chart D (g a)) (chart D (g b))
    (chart G (g a)) (chart G (g b)) (b := g x)
    ⟨⟨c.domain _ _ ha.1,d.domain _ _ ha.2⟩,c.domain _ _ hb.1,d.domain _ _ hb.2⟩
  refine (DFunLike.congr_fun h (m v)).trans ?_
  change ((chart D (g a)).coordChangeL K (chart D (g b)) (g x) (c.model (q.symm v).1),
    (chart G (g a)).coordChangeL K (chart G (g b)) (g x) (d.model (q.symm v).2)) =
    (c.model.prodCongr d.model) (q.symm (q (change E a b x (q.symm v).1,
      change H a b x (q.symm v).2)))
  rw [c.law a b x ha.1 hb.1,d.law a b x ha.2 hb.2,LinearEquiv.symm_apply_apply]
  rfl

lemma joint (h : Underlying E V) (k : Underlying H W) :
    ∃ i, ∃ (l : ∀ x, V.rank.prodMk W.rank x = i),
    Nonempty (Charts E (jointLeft V W i) (fun x => ⟨x,l x⟩)) ∧
    Nonempty (Charts H (jointRight V W i) (fun x => ⟨x,l x⟩)) := by
  let i := (h.n,k.n)
  have l (x : M) : V.rank.prodMk W.rank x = i := Prod.ext (h.level x) (k.level x)
  let j : M → Level (V.rank.prodMk W.rank) i := fun x => ⟨x,l x⟩
  exact ⟨i,l,rebase h.charts ⟨fun x : Level (V.rank.prodMk W.rank) i => ⟨x.val,congrArg Prod.fst x.property⟩,
      continuous_subtype_val.subtype_mk _⟩ j (fun _ => rfl),
    rebase k.charts ⟨fun x : Level (V.rank.prodMk W.rank) i => ⟨x.val,congrArg Prod.snd x.property⟩,
      continuous_subtype_val.subtype_mk _⟩ j (fun _ => rfl)⟩

theorem sums : Forget.sums := by
  intro M K _ E H V W h k
  obtain ⟨i,l,⟨c⟩,⟨d⟩⟩ := joint h k
  obtain ⟨S,s,⟨u⟩⟩ := makeSum c d
  exact ⟨S,s,assembleCharts (V.rank.prodMk W.rank)
    (fun j => (jointLeft V W j).sum (jointRight V W j)) i l u⟩

theorem duals : Forget.duals := by
  intro M K _ E V h
  obtain ⟨L,s,⟨d⟩⟩ := makeScalar K (fun x : M => (⟨x,h.level x⟩ : Level V.rank h.n))
  obtain ⟨D,t,⟨u⟩⟩ := makeHom h.charts d
  exact ⟨L,D,s,t,assembleCharts V.rank (fun i => (V.part i).dual) h.n h.level u⟩

theorem tensors : Forget.tensors := by
  intro M K _ E H V W h k
  obtain ⟨i,l,⟨c⟩,⟨d⟩⟩ := joint h k
  obtain ⟨L,s,⟨a⟩⟩ := makeScalar K (fun x : M => (⟨x,l x⟩ : Level (V.rank.prodMk W.rank) i))
  obtain ⟨D,t,⟨b⟩⟩ := makeHom c a
  obtain ⟨T,r,⟨u⟩⟩ := makeHom b d
  exact ⟨L,D,T,s,t,r,assembleCharts (V.rank.prodMk W.rank)
    (fun j => (jointLeft V W j).tensor (jointRight V W j)) i l u⟩

section Complexification
variable (R : SmoothBundle M ℝ)

def complexFrame (a x : M) :
    (ℂ ⊗[ℝ] R.fiber x) ≃ₗ[ℂ] (Fin R.rank → ℂ) :=
  (LinearEquiv.baseChange ℝ ℂ _ _ (R.coord a x)).trans
    (TensorProduct.piScalarRight ℝ ℂ ℂ (Fin R.rank))

lemma complexFrame_apply (a x : M) (z : ℂ) (v : R.fiber x) (i : Fin R.rank) :
    complexFrame R a x (z ⊗ₜ[ℝ] v) i = R.coord a x v i • z := by
  simp [complexFrame]

lemma complexChange (a b : M) (i : Fin R.rank) (v : ℂ ⊗[ℝ] Vec R) :
    ScalarOn M (R.patch a ∩ R.patch b) (fun x =>
      complexFrame R a x ((LinearEquiv.baseChange ℝ ℂ _ _ (R.coord b x)).symm v) i) := by
  induction v using TensorProduct.inductionOn with
  | tmul z w =>
    simp only [LinearEquiv.baseChange_symm_tmul,complexFrame_apply]
    exact (ContinuousLinearMap.toSpanSingleton ℝ z).contMDiff.comp_contMDiffOn
      (R.transition a b w i)
  | add u v hu hv =>
    simp only [map_add,Pi.add_apply]
    exact ContMDiffOn.add hu hv

def complexBundle : SmoothBundle M ℂ where
  rank := R.rank
  fiber x := ℂ ⊗[ℝ] R.fiber x
  patch := R.patch
  opened := R.opened
  covers := R.covers
  coord := complexFrame R
  transition a b v i := complexChange R a b i
    ((TensorProduct.piScalarRight ℝ ℂ ℂ (Fin R.rank)).symm v)

theorem complexifications : Forget.complexifications := by
  intro M E V h
  obtain ⟨W,⟨k⟩⟩ := existsUnderlying (complexBundle E)
  exact ⟨complexBundle E,W,k,fun _ => LinearEquiv.refl _ _,LinearEquiv.refl _ _,
    fun _ => rfl,complexFrame_apply E,
    fun x => (LinearEquiv.baseChange ℝ ℂ _ _ (h.identify x).symm).trans (k.identify x),
    fun x z v => by
      change k.identify x (z ⊗ₜ[ℝ] (h.identify x).symm (h.identify x v)) = _
      rw [LinearEquiv.symm_apply_apply]
      rfl⟩
end Complexification

def frame (c : Charts E D g) (x : M) : E.fiber x ≃ₗ[K] D.E (g x) :=
  ((E.coord x x).trans c.model).trans
    (VectorBundle.continuousLinearEquivAt K D.F D.E (g x)).symm.toLinearEquiv

lemma readFrame (c : Charts E D g) (a x : M) (h : x ∈ E.patch a) (v : E.fiber x) :
    (chart D (g a) ⟨g x,frame c x v⟩).2 = c.model (E.coord a x v) := by
  have e := c.law x a x (E.covers x) h (E.coord x x v)
  rw [Trivialization.coordChangeL_apply _ _ ⟨c.domain _ _ (E.covers x),c.domain _ _ h⟩] at e
  simp only [change,LinearEquiv.trans_apply,LinearEquiv.symm_apply_apply] at e
  exact e

lemma point_frame (h : Underlying E V) (x : M) (v : E.fiber x) :
    V.point x (h.identify x v) =
      ⟨h.n,⟨⟨x,h.level x⟩,frame h.charts x v⟩⟩ := by
  obtain ⟨n,l,c⟩ := h
  have e := l x
  subst n
  rfl

lemma point_continuousAt {X : Type} [TopologicalSpace X] (h : Underlying E V)
    (f : X → M) (v : ∀ y, E.fiber (f y)) (z : X) (hf : ContinuousAt f z)
    (hv : ContinuousAt (fun y => E.coord (f z) (f y) (v y)) z) :
    ContinuousAt (fun y => V.point (f y) (h.identify (f y) (v y))) z := by
  simp_rw [point_frame]
  apply continuous_sigmaMk.continuousAt.comp
  rw [FiberBundle.continuousAt_totalSpace]
  refine ⟨hf.codRestrict (fun y => h.level (f y)),?_⟩
  apply ((h.charts.model.toContinuousLinearEquiv.continuous.continuousAt).comp hv).congr_of_eventuallyEq
  filter_upwards [hf ((E.opened (f z)).mem_nhds (E.covers (f z)))] with y hy
  exact readFrame h.charts (f z) (f y) hy (v y)

lemma map_continuousAt {X : Type} [TopologicalSpace X] (k : Underlying H W)
    (u : ∀ x, E.fiber x →ₗ[K] H.fiber x) (hu : Regular E H u)
    (f : X → M) (v : ∀ y, E.fiber (f y)) (z : X) (hf : ContinuousAt f z)
    (hv : ContinuousAt (fun y => E.coord (f z) (f y) (v y)) z) :
    ContinuousAt (fun y => W.point (f y) (k.identify (f y) (u (f y) (v y)))) z := by
  apply point_continuousAt k f (fun y => u (f y) (v y)) z hf
  let a := f z
  let p : M → Vec E →L[K] Vec H := fun x =>
    (((H.coord a x).toLinearMap.comp (u x)).comp
      (E.coord a x).symm.toLinearMap).toContinuousLinearMap
  have cp : ContinuousAt p a := by
    rw [continuousAt_clm_apply]
    intro w
    apply continuousAt_pi.mpr
    intro i
    exact (ContMDiffOn.continuousOn (hu a a w i)).continuousAt
      (((E.opened a).inter (H.opened a)).mem_nhds ⟨E.covers a,H.covers a⟩)
  apply ((cp.comp hf).clm_apply hv).congr_of_eventuallyEq
  apply Filter.Eventually.of_forall
  intro y
  change _ = H.coord a (f y) (u (f y) ((E.coord a (f y)).symm (E.coord a (f y) (v y))))
  rw [LinearEquiv.symm_apply_apply]

lemma read_continuousAt (h : Underlying E V) (z : (V.part h.n).Total) :
    ContinuousAt (fun p : (V.part h.n).Total =>
      E.coord z.1.val p.1.val ((frame h.charts p.1.val).symm p.2)) z := by
  have hz : ContinuousAt (fun p : (V.part h.n).Total =>
      (chart (V.part h.n) z.1 p).2) z :=
    ((FiberBundle.continuousAt_totalSpace (V.part h.n).F (id : (V.part h.n).Total → (V.part h.n).Total)).mp (continuousAt_id (x := z))).2
  have hf : ContinuousAt (fun p : (V.part h.n).Total => p.1.val) z :=
    (continuous_subtype_val.comp (FiberBundle.continuous_proj _ _)).continuousAt
  apply (h.charts.model.symm.toContinuousLinearEquiv.continuous.continuousAt.comp hz).congr_of_eventuallyEq
  filter_upwards [hf ((E.opened z.1.val).mem_nhds (E.covers z.1.val))] with p hp
  apply (h.charts.model.eq_symm_apply).mpr
  have e := readFrame h.charts z.1.val p.1.val hp ((frame h.charts p.1.val).symm p.2)
  rw [LinearEquiv.apply_symm_apply] at e
  exact e.symm

lemma read_vector (h : Underlying E V) (p : (V.part h.n).Total) :
    (h.identify p.1.val).symm (V.vector ⟨h.n,p⟩) =
      (frame h.charts p.1.val).symm p.2 := by
  obtain ⟨n,l,c⟩ := h
  change (V.part n).Total at p
  obtain ⟨⟨x,hx⟩,v⟩ := p
  subst n
  rfl

theorem morphisms : Forget.morphisms := by
  intro M K _ E H V W h k u hu
  let t : ∀ x, V.Fiber x →ₗ[K] W.Fiber x := fun x =>
    ((k.identify x).toLinearMap.comp (u x)).comp (h.identify x).symm.toLinearMap
  refine ⟨⟨t,?_⟩,?_⟩
  · apply continuous_sigma_iff.mpr
    intro i
    by_cases e : i = h.n
    · subst i
      apply continuous_iff_continuousAt.mpr
      intro z
      have hf : ContinuousAt (fun p : (V.part h.n).Total => p.1.val) z :=
        (continuous_subtype_val.comp (FiberBundle.continuous_proj _ _)).continuousAt
      apply map_continuousAt k u hu (fun p : (V.part h.n).Total => p.1.val)
        (fun p => (h.identify p.1.val).symm (V.vector ⟨h.n,p⟩)) z hf
      simp_rw [read_vector]
      exact read_continuousAt h z
    · apply continuous_iff_continuousAt.mpr
      intro z
      exact False.elim (e (z.1.property.symm.trans (h.level z.1.val)))
  · intro x v
    change k.identify x (u x ((h.identify x).symm (h.identify x v))) = _
    rw [LinearEquiv.symm_apply_apply]

theorem isomorphisms : Forget.isomorphisms := by
  intro M K _ E H V W h k u hu hv
  obtain ⟨f,hf⟩ := morphisms h k _ hu
  obtain ⟨g,hg⟩ := morphisms k h _ hv
  refine ⟨⟨f,g,?_,?_⟩,hf⟩
  · intro x v
    obtain ⟨v,rfl⟩ := (h.identify x).surjective v
    rw [hf,hg]
    exact congrArg (h.identify x) ((u x).symm_apply_apply v)
  · intro x v
    obtain ⟨v,rfl⟩ := (k.identify x).surjective v
    rw [hg,hf]
    exact congrArg (k.identify x) ((u x).apply_symm_apply v)

/-- The transition comparison identifies the actual fiber coordinates in
every chart, including away from the chart's center. -/
lemma identify_in_chart (h : Underlying E V) (a x : M) (hx : x ∈ E.patch a)
    (v : E.fiber x) :
    ∃ p : (V.part h.n).Total, V.point x (h.identify x v) = ⟨h.n,p⟩ ∧
      (chart (V.part h.n) ⟨a,h.level a⟩ p).2 = h.charts.model (E.coord a x v) :=
  ⟨_,point_frame h x v,readFrame h.charts a x hx v⟩

/-- The same identity on smooth fibers compares any two realizations,
in particular an induced TOP05 operation and the result of forgetting
the corresponding smooth bundle. -/
theorem compare (h : Underlying E V) (k : Underlying E W) :
    ∃ f : V.Iso W, ∀ x v, f.hom.linear x (h.identify x v) = k.identify x v := by
  have reg : Regular E E (fun x => LinearMap.id) := by
    intro a b v i
    exact ContMDiffOn.mono (E.transition b a v i) (fun _ hx => ⟨hx.2,hx.1⟩)
  exact isomorphisms h k (fun x => LinearEquiv.refl K (E.fiber x)) reg reg

end IndexGeometry.GEO12.Forget.Proof
