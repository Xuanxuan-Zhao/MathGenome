import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.FredholmBundle
import Mathlib.Analysis.Calculus.ContDiff.Operations
noncomputable section
open ExpandedFA.Fredholm Bundle JointTopology Filter Topology
namespace IndexGeometry.TOP05.FredholmBundle
variable {X E F : Type*} [TopologicalSpace X]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
set_option maxHeartbeats 300000

omit [CompleteSpace E] in
private theorem projectionIndex (W : Type*) [NormedAddCommGroup W] [NormedSpace ℂ W]
    [FiniteDimensional ℂ W] :
    ∃ hp : IsFredholm (ContinuousLinearMap.fst ℂ E W),
      fredholmIndex _ hp = (Module.finrank ℂ W : ℤ) := by
  let P := ContinuousLinearMap.fst ℂ E W
  have ep : P.range = ⊤ := LinearMap.range_eq_top.mpr fun x => ⟨(x,0),rfl⟩
  have ek : P.ker = LinearMap.range (LinearMap.inr ℂ E W) := LinearMap.ker_fst ℂ E W
  have hp : IsFredholm P := by
    change IsClosed (P.range : Set E) ∧ FiniteDimensional ℂ P.ker ∧
      FiniteDimensional ℂ (E ⧸ P.range)
    rw [ep,ek]
    exact ⟨isClosed_univ, inferInstance, inferInstance⟩
  have ip : fredholmIndex P hp = (Module.finrank ℂ W : ℤ) := by
    unfold fredholmIndex
    rw [ep,ek, ← (LinearEquiv.ofInjective (LinearMap.inr ℂ E W)
      LinearMap.inr_injective).finrank_eq]
    simp [Module.finrank_zero_of_subsingleton]
  exact ⟨hp,ip⟩

omit [CompleteSpace E] [CompleteSpace F] in
private theorem compactSecond (V : Submodule ℂ F) [FiniteDimensional ℂ V] :
    ExpandedFA.Compactness.IsCompactLinearMap
      (V.subtypeL.comp (ContinuousLinearMap.snd ℂ E V)).toLinearMap := by
  let K := V.subtypeL.comp (ContinuousLinearMap.snd ℂ E V)
  have h : K.range ≤ V := by
    rintro _ ⟨x,rfl⟩
    exact x.2.property
  have := Submodule.finiteDimensional_of_le h
  exact compact_of_finiteDimensional_range K

/-- The second summand is a finite-rank perturbation of T after first projection. -/
private theorem augmentedIndex (T : E →L[ℂ] F) (h : IsFredholm T)
    (V : Submodule ℂ F) [FiniteDimensional ℂ V] :
    ∃ h' : IsFredholm (augment T V),
      fredholmIndex (augment T V) h' = fredholmIndex T h + Module.finrank ℂ V := by
  let P := ContinuousLinearMap.fst ℂ E V
  obtain ⟨hp,ip⟩ := projectionIndex (E := E) V
  let K := V.subtypeL.comp (ContinuousLinearMap.snd ℂ E V)
  have hk := compactSecond (E := E) V
  have ht := isFredholm_comp P T hp h
  have hd := ht.add_compact (K := K) hk
  rw [show augment T V = T.comp P + K by rfl]
  refine ⟨hd, ?_⟩
  exact (fredholmIndex_add_compact _ K hk ht hd).trans
    ((fredholmIndex_comp P T hp h ht).trans (congrArg (fredholmIndex T h + ·) ip))

theorem pointIndex : Spec.pointIndex := by
  intro E _ _ _ F _ _ _ T h V _ hs
  obtain ⟨hd, hi⟩ := augmentedIndex T h V
  refine ⟨hd.2.1, ?_⟩
  have e : (augment T V).range = ⊤ := LinearMap.range_eq_top.mpr hs
  unfold fredholmIndex at hi
  rw [e] at hi
  rw [show Module.finrank ℂ (F ⧸ (⊤ : Submodule ℂ F)) = 0 from Module.finrank_zero_of_subsingleton, Nat.cast_zero, sub_zero] at hi
  exact sub_eq_iff_eq_add.mpr hi

omit [CompleteSpace E] [CompleteSpace F] in
private theorem contAugment {T : X → (E →L[ℂ] F)} (ht : Continuous T) (V : Submodule ℂ F) :
    Continuous fun x => augment (T x) V := by
  change Continuous fun x => (T x).comp (ContinuousLinearMap.fst ℂ E V) +
    V.subtypeL.comp (ContinuousLinearMap.snd ℂ E V)
  fun_prop

omit [TopologicalSpace X] in
/-- Complete a surjection to an isomorphism by retaining its kernel coordinates. -/
private theorem localSplit (D : X → (E →L[ℂ] F)) (a : X)
    (hs : Function.Surjective (D a)) [FiniteDimensional ℂ (D a).ker]
    (n : ℕ) (hn : Module.finrank ℂ (D a).ker = n) :
    ∃ p : E →L[ℂ] (Fin n → ℂ), ((D a).prod p).IsInvertible := by
  obtain ⟨q,hq⟩ := Submodule.ClosedComplemented.of_finiteDimensional (D a).ker
  let e : (D a).ker ≃L[ℂ] (Fin n → ℂ) :=
    ContinuousLinearEquiv.ofFinrankEq (by simp [hn])
  let p := e.toContinuousLinearMap.comp q
  have hp (z : (D a).ker) : p z = e z := congrArg e (hq z)
  refine ⟨p, ContinuousLinearEquiv.ofBijective ((D a).prod p) ?_ ?_, rfl⟩
  · apply LinearMap.ker_eq_bot'.mpr
    intro z hz
    let w : (D a).ker := ⟨z,congrArg Prod.fst hz⟩
    have h : e w = e 0 := (hp w).symm.trans ((congrArg Prod.snd hz).trans (map_zero e).symm)
    exact congrArg Subtype.val (e.injective h)
  · apply LinearMap.range_eq_top.mpr
    rintro ⟨y,v⟩
    obtain ⟨z,hz⟩ := hs y
    let w := e.symm (v - p z)
    refine ⟨z + w.val, Prod.ext ?_ ?_⟩
    · change D a (z + w.val) = y
      rw [map_add, hz, show D a w.val = 0 from w.property, add_zero]
    · change p (z + w.val) = v
      rw [map_add, hp, show e w = _ from e.apply_symm_apply _, add_sub_cancel]

omit [CompleteSpace E] [CompleteSpace F] in
private theorem contPair {D : X → (E →L[ℂ] F)} (hc : Continuous D)
    {n : ℕ} (p : E →L[ℂ] (Fin n → ℂ)) :
    Continuous fun x => (D x).prod p := by
  suffices Continuous fun x =>
    (ContinuousLinearMap.inl ℂ F (Fin n → ℂ)).comp (D x) +
      (ContinuousLinearMap.inr ℂ F (Fin n → ℂ)).comp p by
    convert this using 1
    ext <;> simp
  fun_prop

private theorem rightLocal (D : X → (E →L[ℂ] F)) (hc : Continuous D) (a : X)
    (hs : Function.Surjective (D a)) [FiniteDimensional ℂ (D a).ker] :
    ∃ U : Set X, IsOpen U ∧ a ∈ U ∧
      ∃ R : X → (F →L[ℂ] E), ContinuousOn R U ∧
        ∀ x ∈ U, Function.RightInverse (R x) (D x) := by
  obtain ⟨p,hp⟩ := localSplit D a hs _ rfl
  let A := fun x => (D x).prod p
  have ca : Continuous A := contPair hc p
  refine ⟨{x | (A x).IsInvertible},
    ContinuousLinearMap.isOpen_setOfPred_isInvertible.preimage ca, hp,
    fun x => (A x).inverse.comp (ContinuousLinearMap.inl ℂ F _), ?_, ?_⟩
  · intro x hx
    have h : (A x).IsInvertible := hx
    exact ((h.contDiffAt_map_inverse (n := 1)).continuousAt.comp
      ca.continuousAt).continuousWithinAt.clm_comp continuousWithinAt_const
  · intro x hx y
    have h : (A x).IsInvertible := hx
    exact congrArg Prod.fst (h.self_apply_inverse (y,0))

theorem stabilization : Spec.stabilization := by
  intro X _ _ _ E _ _ _ F _ _ _ T hc ht
  classical
  have localExists (a : X) : ∃ V : Submodule ℂ F, FiniteDimensional ℂ V ∧
      ∃ U : Set X, IsOpen U ∧ a ∈ U ∧ ∀ x ∈ U, Function.Surjective (augment (T x) V) := by
    obtain ⟨V,hv⟩ := (T a).range.exists_isCompl
    have := (ht a).2.2
    have := (Submodule.quotientEquivOfIsCompl _ _ hv).finiteDimensional
    have hs : Function.Surjective (augment (T a) V) := by
      intro y
      have hy : y ∈ (T a).range ⊔ V := by rw [hv.sup_eq_top]; trivial
      obtain ⟨_,⟨x,rfl⟩,v,hv',rfl⟩ := Submodule.mem_sup.mp hy
      exact ⟨(x,⟨v,hv'⟩),rfl⟩
    have := (pointIndex _ (ht a) V hs).1
    obtain ⟨U,ho,ha,R,_,hr⟩ := rightLocal _ (contAugment hc V) a hs
    exact ⟨V,inferInstance,U,ho,ha,fun x hx => (hr x hx).surjective⟩
  choose V hv U ho ha hs using localExists
  obtain ⟨s,hcov⟩ := isCompact_univ.elim_finite_subcover U ho
    (fun x _ => Set.mem_iUnion.mpr ⟨x,ha x⟩)
  refine ⟨s.sup V, Module.Finite.of_fg (Submodule.fg_finset_sup s V
    (fun i _ => Module.Finite.iff_fg.mp (hv i))), ?_⟩
  intro x y
  obtain ⟨i,hi,hx⟩ := Set.mem_iUnion₂.mp (hcov (Set.mem_univ x))
  obtain ⟨⟨z,v⟩,he⟩ := hs i x hx y
  exact ⟨(z,⟨v.val,(show V i ≤ s.sup V from Finset.le_sup hi) v.property⟩),he⟩

omit [NormedSpace ℂ E] [CompleteSpace E] in
private theorem assembleEmbedding (r : C(X,ℕ)) {Y : ℕ → Type*} [∀ n, TopologicalSpace (Y n)]
    (g : ∀ n, Y n → Level r n × E) (hg : ∀ n, IsEmbedding (g n)) :
    IsEmbedding (fun z : Σ n, Y n => ((g z.1 z.2).1.val, (g z.1 z.2).2)) := by
  let f : (Σ n, Level r n × E) → X × E := fun z => (z.2.1.val,z.2.2)
  have hf : IsOpenEmbedding f := by
    apply IsOpenEmbedding.of_continuous_injective_isOpenMap
    · exact continuous_sigma_iff.mpr fun n =>
        (continuous_subtype_val.comp continuous_fst).prodMk continuous_snd
    · rintro ⟨n,⟨⟨x,hx⟩,v⟩⟩ ⟨m,⟨⟨y,hy⟩,w⟩⟩ h
      change (x,v) = (y,w) at h
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
      subst m n
      rfl
    · apply isOpenMap_sigma.mpr
      intro n
      have ho : IsOpen {x | r x = n} :=
        (isOpen_discrete ({n} : Set ℕ)).preimage r.continuous
      exact ho.isOpenMap_subtype_val.prodMap IsOpenMap.id
  have he :=
    (isEmbedding_sigmaMap (τ := fun n => Level r n × E) (f₂ := g) Function.injective_id).mpr hg
  exact hf.isEmbedding.comp he

private structure Charts (D : X → (E →L[ℂ] F)) (n : ℕ) where
  cont : Continuous D
  p : X → (E →L[ℂ] (Fin n → ℂ))
  inv : ∀ a, ((D a).prod (p a)).IsInvertible

namespace Charts
variable {D : X → (E →L[ℂ] F)} {n : ℕ} (C : Charts D n)

/-- Inverting this pair on the two summands gives the local right inverse
and the parametrization of the kernel, respectively. -/
private def A (a x : X) := (D x).prod (C.p a)
private def j (a x : X) := (C.A a x).inverse.comp (ContinuousLinearMap.inr ℂ F (Fin n → ℂ))

omit [CompleteSpace E] [CompleteSpace F] in
private theorem pair {a x : X} (h : (C.A a x).IsInvertible) (v : Fin n → ℂ) :
    (D x (C.j a x v), C.p a (C.j a x v)) = (0,v) :=
  h.self_apply_inverse (0,v)

omit [CompleteSpace E] [CompleteSpace F] in
private theorem recover {a x : X} (h : (C.A a x).IsInvertible) (z : E) (hz : D x z = 0) :
    C.j a x (C.p a z) = z := by
  change (C.A a x).inverse (0,C.p a z) = z
  rw [← hz]
  exact h.inverse_apply_self z

omit [CompleteSpace F] in
private theorem contJ {a x : X} (h : (C.A a x).IsInvertible) : ContinuousAt (C.j a) x :=
  ((h.contDiffAt_map_inverse (n := 1)).continuousAt.comp
    (show Continuous (C.A a) from contPair C.cont _).continuousAt).clm_comp continuousAt_const

private def core : VectorBundleCore ℂ X (Fin n → ℂ) X where
  baseSet a := {x | (C.A a x).IsInvertible}
  isOpen_baseSet a := ContinuousLinearMap.isOpen_setOfPred_isInvertible.preimage
    (show Continuous (C.A a) from contPair C.cont _)
  indexAt := id
  mem_baseSet_at := C.inv
  coordChange a b x := (C.p b).comp (C.j a x)
  continuousOn_coordChange _ _ _ hx :=
    (continuousAt_const.clm_comp (C.contJ hx.1)).continuousWithinAt
  coordChange_self _ _ hx v := congrArg Prod.snd (C.pair hx v)
  coordChange_comp _ _ c _ hx v := congrArg (C.p c)
    (C.recover hx.1.2 _ (congrArg Prod.fst (C.pair hx.1.1 v)))

private def equiv (x : X) : C.core.Fiber x ≃ₗ[ℂ] (D x).ker :=
  { ((C.j x x).toLinearMap.codRestrict (D x).ker
      (fun v => congrArg Prod.fst (C.pair (C.inv x) v))) with
    invFun := fun z => C.p x z
    left_inv := fun v => congrArg Prod.snd (C.pair (C.inv x) v)
    right_inv := fun z => Subtype.ext (C.recover (C.inv x) z z.property) }

private def realization (z : C.core.TotalSpace) : X × E := (z.1,(C.equiv z.1 z.2).val)

/-- In a fixed chart the fiber coordinate is simply p applied to the ambient vector. -/
private theorem embed : IsEmbedding C.realization := by
  have ct : Continuous C.realization := by
    apply continuous_iff_continuousAt.mpr
    intro z
    have ht := (FiberBundle.continuousAt_totalSpace (Fin n → ℂ)
      (id : C.core.TotalSpace → C.core.TotalSpace) (x₀ := z)).mp continuousAt_id
    have h : ContinuousAt (fun w : C.core.TotalSpace =>
        C.p z.1 (C.realization w).2) z := ht.2
    have hj : ContinuousAt (fun w : C.core.TotalSpace => C.j z.1 w.1) z :=
      (C.contJ (a := z.1) (x := z.1) (C.inv z.1)).comp C.core.continuous_proj.continuousAt
    refine C.core.continuous_proj.continuousAt.prodMk ?_
    apply (hj.clm_apply h).congr
    have ho : ∀ᶠ w in 𝓝 z, w.1 ∈ C.core.baseSet z.1 :=
      C.core.continuous_proj.continuousAt.eventually
        ((C.core.isOpen_baseSet z.1).eventually_mem (C.core.mem_baseSet_at z.1))
    exact ho.mono fun w hw => C.recover hw _ (C.equiv w.1 w.2).property
  constructor
  · apply isInducing_iff_nhds.mpr
    intro z
    refine le_antisymm (map_le_iff_le_comap.mp (ct.tendsto z)) ?_
    let l := comap C.realization (𝓝 (C.realization z))
    have t : Tendsto C.realization l (𝓝 (C.realization z)) := tendsto_comap
    change l ≤ 𝓝 z
    rw [← Filter.map_id (f := l)]
    change Tendsto id l (𝓝 z)
    exact ((C.core.localTrivAt z.1).tendsto_nhds_iff
      (show z ∈ (C.core.localTrivAt z.1).source from C.core.mem_baseSet_at _)).mpr
        ⟨(continuous_fst.tendsto (C.realization z)).comp t,
          (((C.p z.1).continuous.comp continuous_snd).tendsto (C.realization z)).comp t⟩
  · rintro ⟨x,v⟩ ⟨y,w⟩ h
    obtain rfl : x = y := congrArg Prod.fst h
    have e : v = w := (C.equiv x).injective (Subtype.ext (congrArg Prod.snd h))
    rw [e]
end Charts

private theorem buildBundle (D : X → (E →L[ℂ] F)) (hc : Continuous D)
    (hs : ∀ x, Function.Surjective (D x)) (hf : ∀ x, FiniteDimensional ℂ (D x).ker)
    (r : C(X,ℕ)) (hr : ∀ x, r x = Module.finrank ℂ (D x).ker) :
    Nonempty (KernelBundle D) := by
  classical
  have ex (n : ℕ) : Nonempty (Charts (fun x : Level r n => D x.val) n) := by
    have hp (a : Level r n) : ∃ p : E →L[ℂ] (Fin n → ℂ),
        ((D a.val).prod p).IsInvertible := by
      have := hf a.val
      exact localSplit (fun x : Level r n => D x.val) a (hs a.val) n ((hr a.val).symm.trans a.property)
    choose p h using hp
    exact ⟨hc.comp continuous_subtype_val,p,h⟩
  let C := fun n => Classical.choice (ex n)
  let B : PlaneBundle ℂ X := {
    rank := r
    part := fun n => {
      F := Fin n → ℂ
      E := (C n).core.Fiber
      addE := fun _ => inferInstanceAs (IsTopologicalAddGroup (Fin n → ℂ))
      smulE := fun _ => inferInstanceAs (ContinuousSMul ℂ (Fin n → ℂ)) }
    dimension := fun n => by change Module.finrank ℂ (Fin n → ℂ) = n; simp }
  let e : ∀ x, B.Fiber x ≃ₗ[ℂ] (D x).ker := fun x => (C (r x)).equiv ⟨x,rfl⟩
  refine ⟨B,e,?_,hr⟩
  have he := assembleEmbedding r (Y := fun n => (C n).core.TotalSpace)
    (fun n => (C n).realization) (fun n => (C n).embed)
  have eq : (fun p : B.Total => (B.proj p, (e (B.proj p) (B.vector p)).val)) =
      fun p : Σ n, (C n).core.TotalSpace =>
        (((C p.1).realization p.2).1.val, ((C p.1).realization p.2).2) := by
    funext p
    obtain ⟨n,⟨⟨x,h⟩,v⟩⟩ := p
    change r x = n at h
    subst n
    rfl
  rw [eq]
  exact he

theorem kernels : Spec.kernels := by
  intro X _ E _ _ _ F _ _ _ T hc ht V hv hs
  let D := fun x => augment (T x) V
  have cd : Continuous D := contAugment hc V
  have hf : ∀ x, FiniteDimensional ℂ (D x).ker := fun x =>
    (pointIndex _ (ht x) V (hs x)).1
  have cr : Continuous (fun x => Module.finrank ℂ (D x).ker) := by
    apply continuous_iff_continuousAt.mpr
    intro a
    apply (continuousAt_const (y := Module.finrank ℂ (D a).ker)).congr
    filter_upwards [(hc.tendsto a).eventually (fredholmIndex_eventually_eq _ (ht a))] with x hx
    obtain ⟨h,he⟩ := hx
    have ha := (pointIndex _ (ht a) V (hs a)).2
    have hx' := (pointIndex _ h V (hs x)).2
    rw [he] at hx'
    exact_mod_cast (sub_left_injective (ha.trans hx'.symm))
  refine ⟨buildBundle D cd hs hf ⟨_,cr⟩ (fun _ => rfl),fun a => ?_⟩
  have := hf a
  exact rightLocal D cd a (hs a)

end IndexGeometry.TOP05.FredholmBundle
