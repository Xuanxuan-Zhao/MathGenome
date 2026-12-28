import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Common.VCompare
noncomputable section
namespace JointTopology.Comparison
open SmoothManifolds ModelData BundleData BundleOperationsData Bundle
open scoped Bundle TensorProduct
universe u v w z t l
variable {n r : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
  {S : Manifold n a M} {ι : Type v} {E : M → Type w}
  [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [TopologicalSpace (TotalSpace (Euclidean r) E)]
  (B : SmoothVectorBundle S r ι E)

open Filter Topology
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

private theorem transfer {X Y H K : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace H] [TopologicalSpace K] {p : X → M} {q : Y → M}
    (c : Trivialization H p) (d : Trivialization K q)
    (f : X → Y) (over : ∀ x, q (f x) = p x) (x : X)
    (hc : p x ∈ c.baseSet) (hd : p x ∈ d.baseSet)
    (g : X → K) (hg : ContinuousAt g x)
    (eq : ∀ y, p y ∈ c.baseSet → p y ∈ d.baseSet → g y = (d (f y)).2) :
    ContinuousAt f x := by
  have hp := c.continuousAt_proj (c.mem_source.mpr hc)
  apply d.continuousAt_of_comp_left
  · exact (show q ∘ f = p from funext over).symm ▸ hp
  · rwa [over]
  apply (hp.prodMk hg).congr
  filter_upwards [hp.preimage_mem_nhds (c.open_baseSet.mem_nhds hc),
    hp.preimage_mem_nhds (d.open_baseSet.mem_nhds hd)] with y hy hz
  exact Prod.ext ((over y).symm.trans (d.coe_fst (d.mem_source.mpr
    (show q (f y) ∈ d.baseSet by rw [over]; exact hz))).symm) (eq y hy hz)

private theorem identify (V : VBundle ℝ M) (e : ∀ x, E x ≃ₗ[ℝ] V.E x)
    (charts : ∀ i, ∃ d : Trivialization V.F (π V.F V.E), d.IsLinear ℝ ∧
      d.baseSet = B.baseSet i ∧ ∃ f : V.F → Euclidean r,
        ∀ x, x ∈ B.baseSet i → ∀ v, f (d ⟨x,e x v⟩).2 = (B.trivialization i ⟨x,v⟩).2) :
    Identifies B V e := by
  have localModel (x : M) : ∃ i, ∃ d : Trivialization V.F (π V.F V.E),
      x ∈ (B.trivialization i).baseSet ∧ x ∈ d.baseSet ∧
      ∃ A : V.F ≃L[ℝ] Euclidean r, ∀ y, y ∈ d.baseSet → ∀ v,
        A (d ⟨y,e y v⟩).2 = (B.trivialization i ⟨y,v⟩).2 := by
    obtain ⟨i,hi⟩ := B.covers x
    obtain ⟨d,hd,hdom,f,hf⟩ := charts i
    let := B.linear i
    have hc : x ∈ (B.trivialization i).baseSet := by rwa [B.trivialization_baseSet]
    have hx : x ∈ d.baseSet := by rwa [hdom]
    let L := (e x).trans (d.linearEquivAt ℝ x hx)
    let A := (L.symm.trans ((B.trivialization i).linearEquivAt ℝ x hc)).toContinuousLinearEquiv
    have hA : ⇑A = f := by
      funext w
      obtain ⟨v,rfl⟩ := L.surjective w
      change (B.trivialization i).linearEquivAt ℝ x hc (L.symm (L v)) = _
      rw [L.symm_apply_apply]
      exact (hf x hi v).symm
    refine ⟨i,d,hc,hx,A,?_⟩
    rw [hA,hdom]
    exact hf
  let h : TotalSpace (Euclidean r) E ≃ V.Total :=
    { toFun := fun p => ⟨p.1,e p.1 p.2⟩
      invFun := fun p => ⟨p.1,(e p.1).symm p.2⟩
      left_inv := fun ⟨x,v⟩ => by simp
      right_inv := fun ⟨x,v⟩ => by simp }
  refine ⟨{ toEquiv := h, continuous_toFun := ?_, continuous_invFun := ?_ }, fun _ _ => rfl⟩
  · apply continuous_iff_continuousAt.mpr
    intro p
    obtain ⟨i,d,hc,hd,A,ha⟩ := localModel p.1
    let c := B.trivialization i
    refine transfer c d h (fun _ => rfl) p hc hd (fun y => A.symm (c y).2)
      (A.symm.continuous.continuousAt.comp (c.continuousAt (c.mem_source.mpr hc)).snd) ?_
    exact fun y _ hy => A.symm_apply_eq.mpr (ha y.1 hy y.2).symm
  · apply continuous_iff_continuousAt.mpr
    intro p
    obtain ⟨i,d,hc,hd,A,ha⟩ := localModel p.1
    refine transfer d (B.trivialization i) h.symm (fun _ => rfl) p hd hc (fun y => A (d y).2)
      (A.continuous.continuousAt.comp (d.continuousAt (d.mem_source.mpr hd)).snd) ?_
    intro y hy _
    simpa only [LinearEquiv.apply_symm_apply] using! ha y.1 hy ((e y.1).symm y.2)

theorem present : Spec.present.{u,v,w} := by
  intro n r a M _ S ι E _ _ _ B H _ _ A
  let : FiniteDimensional ℝ H := Module.Finite.of_injective A.toLinearMap A.injective
  let C := A.toContinuousLinearEquiv
  let c := B.trivialization
  let lin : ∀ i, (c i).IsLinear ℝ := B.linear
  have mem (i) {x} : x ∈ (c i).baseSet ↔ x ∈ B.baseSet i := by
    rw [show (c i).baseSet = _ from B.trivialization_baseSet i]
  let g := fun i j x => (C.trans (((c i).coordChangeL ℝ (c j) x).trans C.symm)).toContinuousLinearMap
  have app (i j) (x) (hi : x ∈ B.baseSet i) (hj : x ∈ B.baseSet j) (v : H) :
      g i j x v = C.symm ((c i).coordChange (c j) x (C v)) := by
    change C.symm ((c i).coordChangeL ℝ (c j) x (C v)) = _
    rw [Trivialization.coordChangeL_apply' _ _ ⟨(mem i).mpr hi,(mem j).mpr hj⟩]
    rfl
  let Z : VectorBundleCore ℝ M H ι := {
    baseSet := B.baseSet
    isOpen_baseSet := fun i => B.trivialization_baseSet i ▸ (B.trivialization i).open_baseSet
    indexAt := fun x => (B.covers x).choose
    mem_baseSet_at := fun x => (B.covers x).choose_spec
    coordChange := g
    coordChange_self := by
      intro i x hx v
      rw [app i i x hx hx, Trivialization.coordChange_same_apply _ ((mem i).mpr hx),
        C.symm_apply_apply]
    coordChange_comp := by
      rintro i j k x ⟨⟨hi,hj⟩,hk⟩ v
      rw [app j k x hj hk, app i j x hi hj, app i k x hi hk, C.apply_symm_apply,
        Trivialization.coordChange_coordChange _ _ _ ((mem i).mpr hi) ((mem j).mpr hj)]
    continuousOn_coordChange := by
      intro i j
      refine continuousOn_clm_apply.mpr fun v => ?_
      refine ContinuousOn.congr (f := fun x => C.symm ((c i).coordChange (c j) x (C v))) ?_
        (fun x hx => app i j x hx.1 hx.2 v)
      rintro x ⟨hi,hj⟩
      have h := (c i).continuousAt_symm_prodMk_left (v := C v) ((mem i).mpr hi)
      have ht := (c j).continuousAt ((c j).mem_source.mpr
        (show π (Euclidean r) E ((c i).toOpenPartialHomeomorph.symm (x,C v)) ∈ (c j).baseSet by
          rw [(c i).proj_symm_apply' ((mem i).mpr hi)]
          exact (mem j).mpr hj))
      exact (C.symm.continuous.continuousAt.comp (ht.comp (f := fun y => (c i).toOpenPartialHomeomorph.symm (y,C v)) h).snd).continuousWithinAt }
  let V : VBundle ℝ M := { F := H, E := Z.Fiber, addE := fun _ => inferInstanceAs (IsTopologicalAddGroup H), smulE := fun _ => inferInstanceAs (ContinuousSMul ℝ H) }
  let e : ∀ x, E x ≃ₗ[ℝ] V.E x := fun x =>
    ((c (Z.indexAt x)).linearEquivAt ℝ x ((mem _).mpr (Z.mem_baseSet_at x))).trans A.symm
  have coords (i) (x) (hx : x ∈ B.baseSet i) (v : E x) :
      A (Z.localTriv i ⟨x,e x v⟩).2 = (c i ⟨x,v⟩).2 := by
    change C (g (Z.indexAt x) i x (C.symm (c (Z.indexAt x) ⟨x,v⟩).2)) = _
    rw [app _ i x (Z.mem_baseSet_at x) hx, C.apply_symm_apply, C.apply_symm_apply]
    exact Trivialization.coordChange_apply_snd _ _ (p := ⟨x,v⟩) ((mem _).mpr (Z.mem_baseSet_at x))
  have atlas (i) : MemTrivializationAtlas (Z.localTriv i) := ⟨i,rfl⟩
  have total := identify B V e (fun i => ⟨Z.localTriv i, inferInstance,rfl,A,coords i⟩)
  exact ⟨⟨V,e,A,Z.localTriv,atlas,fun _ => rfl,coords,total⟩,rfl,fun _ => rfl⟩

theorem pull : Spec.pull.{u,v,w,l} := by
  intro n r a M _ S ι E _ _ _ B P m b N _ T f hf R
  let := R.space.topology
  let g : C(N,M) := ⟨f, continuous_iff_continuousAt.mpr fun x => (hf x).1⟩
  apply identify
  intro i
  let := P.atlas i
  refine ⟨(P.chart i).pullback g, inferInstanceAs (((P.chart i).pullback g).IsLinear ℝ), ?_, P.model, ?_⟩
  · change f ⁻¹' (P.chart i).baseSet = _
    rw [P.domain,R.baseSet]
  intro x hx v
  rw [R.baseSet] at hx
  exact (P.coords i _ hx v).trans (R.coordinates i x hx v).symm

theorem sum : Spec.sum.{u,v,w,t,z} := by
  intro n r a M _ S ι E _ _ _ B s κ G _ _ _ D P Q R
  let := R.space.topology
  apply identify
  rintro ⟨i,j⟩
  let := P.atlas i
  let := Q.atlas j
  refine ⟨(P.chart i).prod (Q.chart j), inferInstanceAs (((P.chart i).prod (Q.chart j)).IsLinear ℝ), ?_,
    fun v : P.V.F × Q.V.F => Fin.append (P.model v.1) (Q.model v.2), ?_⟩
  · change (P.chart i).baseSet ∩ (Q.chart j).baseSet = _
    rw [P.domain,Q.domain,R.baseSet]
  intro x hx v
  have h := hx
  rw [R.baseSet] at h
  funext k
  refine Fin.addCases (fun l => ?_) (fun l => ?_) k
  · dsimp only
    rw [Fin.append_left]
    exact (congrFun (P.coords i x h.1 v.1) l).trans (R.coordinates_left _ x hx v l).symm
  · dsimp only
    rw [Fin.append_right]
    exact (congrFun (Q.coords j x h.2 v.2) l).trans (R.coordinates_right _ x hx v l).symm

variable (P : Presentation B)
attribute [local instance] Presentation.atlas

private theorem frame (i : ι) (x : M) (hx : x ∈ B.baseSet i) (v : Euclidean r) :
    (P.e x).symm ((P.chart i).symmL ℝ x (P.model.symm v)) =
      (B.trivialization i).symm x v := by
  have h := P.coords i x hx ((B.trivialization i).symm x v)
  have hc : x ∈ (B.trivialization i).baseSet := by rwa [B.trivialization_baseSet]
  let := B.linear i
  rw [← Trivialization.linearEquivAt_symm_apply (R := ℝ) _ _ hc] at h
  change _ = (B.trivialization i).linearEquivAt ℝ x hc
    (((B.trivialization i).linearEquivAt ℝ x hc).symm v) at h
  rw [LinearEquiv.apply_symm_apply] at h
  rw [Trivialization.symmL_apply _ (by rwa [P.domain]), ← h, P.model.symm_apply_apply,
    Trivialization.symm_apply_apply_mk _ (by rwa [P.domain]), LinearEquiv.symm_apply_apply]
  rw [h]
  rfl

private instance scalarAtlas : MemTrivializationAtlas (Trivial.trivialization M ℝ) := ⟨rfl⟩

theorem dual : Spec.dual.{u,v,w} := by
  intro n r a M _ S ι E _ _ _ B P R
  let := R.space.topology
  apply identify
  intro i
  let d := (P.chart i).continuousLinearMap (RingHom.id ℝ) (Trivial.trivialization M ℝ)
  have hl : d.IsLinear ℝ := by unfold d; infer_instance
  refine ⟨d,hl,?_,fun L : P.V.F →L[ℝ] ℝ => fun j => L (P.model.symm (Pi.single j 1)),?_⟩
  · change (P.chart i).baseSet ∩ Set.univ = _
    rw [P.domain,Set.inter_univ,R.baseSet]
  intro x hx v
  rw [R.baseSet] at hx
  funext j
  rw [R.coordinates i x hx]
  change (Trivial.trivialization M ℝ).continuousLinearMapAt ℝ x
    (v ((P.e x).symm ((P.chart i).symmL ℝ x (P.model.symm (Pi.single j 1))))) = _
  rw [Trivialization.continuousLinearMapAt_apply_of_mem ℝ _ (Set.mem_univ x),frame B P i x hx]
  rfl

private def probe (j : Fin r) : P.V.F →L[ℝ] ℝ :=
  ((LinearMap.proj j).comp P.model.toLinearMap).toContinuousLinearMap

private theorem probe_eval (i : ι) (x : M) (hx : x ∈ B.baseSet i)
    (v : E x) (j : Fin r) :
    let d := (P.chart i).continuousLinearMap (RingHom.id ℝ) (Trivial.trivialization M ℝ)
    (d.symmL ℝ x (probe B P j)) (P.e x v) = (B.trivialization i ⟨x,v⟩).2 j := by
  intro d
  have hi : x ∈ (P.chart i).baseSet := by rwa [P.domain]
  have hd : x ∈ d.baseSet := ⟨hi,Set.mem_univ x⟩
  let φ := d.symmL ℝ x (probe B P j)
  let w := (P.chart i).continuousLinearMapAt ℝ x (P.e x v)
  have h := congrArg (fun L : P.V.F →L[ℝ] ℝ => L w)
    (Trivialization.continuousLinearMapAt_symmL (R := ℝ) d hd (probe B P j))
  rw [Trivialization.continuousLinearMapAt_apply_of_mem _ d hd] at h
  change (Trivial.trivialization M ℝ).continuousLinearMapAt ℝ x
    (φ ((P.chart i).symmL ℝ x w)) = P.model w j at h
  unfold w at h
  rw [Trivialization.symmL_continuousLinearMapAt _ hi,
      Trivialization.continuousLinearMapAt_apply_of_mem ℝ _ (Set.mem_univ x),
      Trivialization.continuousLinearMapAt_apply_of_mem ℝ _ hi, P.coords i x hx] at h
  exact h

theorem tensor : Spec.tensor.{u,v,w,t,z} := by
  intro n r a M _ S ι E _ _ _ B s κ G _ _ _ D P Q R
  let := R.space.topology
  apply identify
  rintro ⟨i,j⟩
  let d := (P.chart i).continuousLinearMap (RingHom.id ℝ) (Trivial.trivialization M ℝ)
  let c := d.continuousLinearMap (RingHom.id ℝ) (Q.chart j)
  have hl : c.IsLinear ℝ := by unfold c d; infer_instance
  refine ⟨c,hl,?_,fun L : (P.V.F →L[ℝ] ℝ) →L[ℝ] Q.V.F => fun k =>
    Q.model (L (probe B P (finProdFinEquiv.symm k).1)) (finProdFinEquiv.symm k).2,?_⟩
  · change ((P.chart i).baseSet ∩ Set.univ) ∩ (Q.chart j).baseSet = _
    rw [P.domain,Q.domain,Set.inter_univ,R.baseSet]
  intro x hx v
  have h := hx
  rw [R.baseSet] at h
  have hj : x ∈ (Q.chart j).baseSet := by rw [Q.domain]; exact h.2
  have hc : x ∈ (R.space.bundle.trivialization (i,j)).baseSet := by
    rwa [R.space.bundle.trivialization_baseSet]
  let := R.space.bundle.linear (i,j)
  funext k
  obtain ⟨⟨a,b⟩,rfl⟩ := finProdFinEquiv.surjective k
  dsimp only
  rw [Equiv.symm_apply_apply]
  let φ := d.symmL ℝ x (probe B P a)
  let T := (TensorProduct.congr (P.e x) (Q.e x)).trans (P.V.tensorEquiv Q.V x)
  let U := (R.space.bundle.trivialization (i,j)).linearEquivAt ℝ x hc
  let W := Q.model.toLinearMap.comp ((Q.chart j).continuousLinearMapAt ℝ x).toLinearMap
  let L : E x ⊗[ℝ] G x →ₗ[ℝ] Q.V.E x :=
    { toFun := fun u => (show P.V.dual.E x →L[ℝ] Q.V.E x from T u) φ
      map_add' := by intro u v; rw [map_add]; rfl
      map_smul' := by intro c u; rw [map_smul]; rfl }
  change W (L v) b = U v (finProdFinEquiv (a,b))
  induction v using TensorProduct.inductionOn with
  | add v w hv hw => simp only [map_add,Pi.add_apply,hv,hw]
  | tmul v w =>
    change W (φ (P.e x v) • Q.e x w) b = (R.space.bundle.trivialization (i,j)
      ⟨x,v ⊗ₜ[ℝ] w⟩).2 (finProdFinEquiv (a,b))
    have he : φ (P.e x v) = _ := probe_eval B P i x h.1 v a
    rw [R.coordinates _ x hx,he,map_smul,Pi.smul_apply,smul_eq_mul]
    exact congrArg (_ * ·) (congrFun ((congrArg Q.model
      (Trivialization.continuousLinearMapAt_apply_of_mem ℝ _ hj (Q.e x w))).trans
      (Q.coords j x h.2 w)) b)

private theorem expansion (i : ι) (x : M) (hx : x ∈ B.baseSet i) (v : P.V.E x) :
    (P.e x).symm v = ∑ j : Fin r, P.model (P.chart i ⟨x,v⟩).2 j •
      (B.trivialization i).symm x (Pi.single j 1) := by
  let := B.linear i
  have hc : x ∈ (B.trivialization i).baseSet := by rwa [B.trivialization_baseSet]
  let U := (B.trivialization i).linearEquivAt ℝ x hc
  apply U.injective
  rw [map_sum]
  have h (j : Fin r) : U ((B.trivialization i).symm x (Pi.single j 1)) = Pi.single j 1 :=
    U.apply_symm_apply _
  have he := P.coords i x hx ((P.e x).symm v)
  rw [LinearEquiv.apply_symm_apply] at he
  change _ = U _ at he
  rw [← he]
  funext k
  simp [map_smul,h,Finset.sum_apply,Pi.single_apply]

private theorem csum {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [AddCommMonoid Y] [ContinuousAdd Y] {x : X} {f : Fin r → X → Y}
    (hf : ∀ i, ContinuousAt (f i) x) : ContinuousAt (fun y => ∑ i, f i y) x :=
  tendsto_finsetSum _ fun i _ => hf i

private theorem morph {s : ℕ} {κ : Type t} {G : M → Type z}
    [∀ x, AddCommGroup (G x)] [∀ x, Module ℝ (G x)]
    [TopologicalSpace (TotalSpace (Euclidean s) G)]
    (D : SmoothVectorBundle S s κ G) (Q : Presentation D)
    (L : ∀ x, E x →ₗ[ℝ] G x) (hL : BundleDefs.IsMorphism B D L) :
    Continuous (fun p : P.V.Total =>
      (⟨p.1,Q.e p.1 (L p.1 ((P.e p.1).symm p.2))⟩ : Q.V.Total)) := by
  apply continuous_iff_continuousAt.mpr
  intro p
  obtain ⟨i,hi⟩ := B.covers p.1
  obtain ⟨j,hj⟩ := D.covers p.1
  have hc : p.1 ∈ (P.chart i).baseSet := by rwa [P.domain]
  have hd : p.1 ∈ (Q.chart j).baseSet := by rwa [Q.domain]
  let C := fun k : Fin r => fun x : M => (D.trivialization j
    ⟨x,L x ((B.trivialization i).symm x (Pi.single k 1))⟩).2
  let a := fun y : P.V.Total => P.model (P.chart i y).2
  have ha : ContinuousAt a p := P.model.toContinuousLinearEquiv.continuous.continuousAt.comp
    ((P.chart i).continuousAt ((P.chart i).mem_source.mpr hc)).snd
  have hp := (P.chart i).continuousAt_proj ((P.chart i).mem_source.mpr hc)
  refine transfer (P.chart i) (Q.chart j) _ (fun _ => rfl) p hc hd
    (fun y => Q.model.symm (∑ k, a y k • C k y.1)) ?_ ?_
  · refine Q.model.symm.toContinuousLinearEquiv.continuous.continuousAt.comp
      (f := fun y : P.V.Total => ∑ k, a y k • C k y.1) ?_
    apply csum
    intro k
    exact ((continuous_apply k).continuousAt.comp ha).smul
      ((show ContinuousAt (C k) p.1 from (hL i j k p.1 ⟨hi,hj⟩).1).comp hp)
  intro y hy hz
  rw [P.domain] at hy
  rw [Q.domain] at hz
  apply Q.model.injective
  rw [LinearEquiv.apply_symm_apply]
  refine Eq.trans ?_ (Q.coords j y.1 hz (L y.1 ((P.e y.1).symm y.2))).symm
  let := D.linear j
  have ht : y.1 ∈ (D.trivialization j).baseSet := by rwa [D.trivialization_baseSet]
  let U := (D.trivialization j).linearEquivAt ℝ y.1 ht
  change _ = U (L y.1 ((P.e y.1).symm y.2))
  rw [expansion B P i _ hy]
  simp only [map_sum,map_smul]
  rfl

theorem iso : Spec.iso.{u,v,w,t,z} := by
  intro n r a M _ S ι E _ _ _ B s κ G _ _ _ D P Q L
  refine ⟨⟨fun x => ((P.e x).symm.trans (L.val x)).trans (Q.e x),
    morph B P D Q _ L.property.1, morph D Q B P _ L.property.2⟩,?_⟩
  intro x v
  change Q.e x (L.val x ((P.e x).symm (P.e x v))) = _
  rw [LinearEquiv.symm_apply_apply]

theorem metric : Spec.metric.{u,v,w} := by
  intro n r a M _ S ι E _ _ _ B P g
  let m := fun x (u v : P.V.E x) => g.form x ((P.e x).symm u) ((P.e x).symm v)
  refine ⟨{ inner := m
            symm := fun x u v => by simp [m,g.symmetric x ((P.e x).symm u)]
            add := fun x u v w => by simp [m]
            smul := fun x u c v => by simp [m]
            pos := fun x u hu => g.positive x _ (by simpa using hu)
            continuous := ?_ },fun x u v => by simp [m]⟩
  apply continuous_iff_continuousAt.mpr
  intro p
  obtain ⟨i,hi⟩ := B.covers p.1
  let c := (P.chart i).prod (P.chart i)
  have hc : p.1 ∈ c.baseSet := by
    have h : p.1 ∈ (P.chart i).baseSet := by rwa [P.domain]
    exact ⟨h,h⟩
  have hp := c.continuousAt_proj (c.mem_source.mpr hc)
  have h := (c.continuousAt (c.mem_source.mpr hc)).snd
  let a := fun y : (P.V.sum P.V).Total => P.model (c y).2.1
  let b := fun y : (P.V.sum P.V).Total => P.model (c y).2.2
  have ha : ContinuousAt a p := P.model.toContinuousLinearEquiv.continuous.continuousAt.comp h.fst
  have hb : ContinuousAt b p := P.model.toContinuousLinearEquiv.continuous.continuousAt.comp h.snd
  let C := fun (j k : Fin r) (x : M) => g.form x
    ((B.trivialization i).symm x (Pi.single j 1)) ((B.trivialization i).symm x (Pi.single k 1))
  have cont : ContinuousAt (fun y : (P.V.sum P.V).Total =>
      ∑ j, ∑ k, a y j * (b y k * C j k y.1)) p := by
    apply csum
    intro j
    apply csum
    intro k
    exact ((continuous_apply j).continuousAt.comp ha).mul
      (((continuous_apply k).continuousAt.comp hb).mul
        ((show ContinuousAt (C j k) p.1 from (g.smooth i j k p.1 hi).1).comp hp))
  apply cont.congr
  filter_upwards [hp.preimage_mem_nhds (c.open_baseSet.mem_nhds hc)] with y hy
  have hx : y.1 ∈ B.baseSet i := by rw [← P.domain]; exact hy.1
  change _ = g.form y.1 ((P.e y.1).symm y.2.1) ((P.e y.1).symm y.2.2)
  rw [expansion B P i _ hx,expansion B P i _ hx]
  simp only [map_sum,map_smul,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ =>
    mul_left_comm (a y j) (b y k) (C j k y.1)

end JointTopology.Comparison
