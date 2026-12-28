import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.FrameOrthogonalCharts
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Ch05.Frames

noncomputable section
namespace JointTopology.Bundles.FrameOrthogonalCharts
open SmoothManifolds.ModelData SmoothManifolds.BundleData Frames FrameEquivalence SmoothFrames
open SmoothManifolds.FrameData Filter
variable {n t r s k : ℕ} {K X Y : Type} [RCLike K] [TopologicalSpace X] [TopologicalSpace Y]
  {S : Manifold n .euclidean X} {T : Manifold t .euclidean Y} {V W : VBundle K X}

private def pairing (m : W.Metric) (x : X) (v : W.E x) : W.E x →ₗ[K] K where
  toFun := m.inner x v
  map_add' := m.add x v
  map_smul' := m.smul x v

section
variable (m : W.Metric) (i : V.MapOver W (ContinuousMap.id X)) (x : X)

private def fiber : V.E x →ₗ[K] W.E x := i.linear x

private def normal : Submodule K (W.E x) :=
  ⨅ v : V.E x, LinearMap.ker (pairing m x (fiber i x v))

private theorem mem (w : W.E x) : w ∈ normal m i x ↔ ∀ v, m.inner x (fiber i x v) w = 0 :=
  Submodule.mem_iInf _

private def rows (a : Std K V.rank ≃ₗ[K] V.E x) : W.E x →ₗ[K] Std K V.rank :=
  LinearMap.pi fun j => pairing m x (fiber i x (a (Pi.single j 1)))

private theorem rows_zero (a : Std K V.rank ≃ₗ[K] V.E x) (w : W.E x) :
    rows m i x a w = 0 ↔ w ∈ normal m i x := by
  rw [mem]
  refine ⟨fun h v => ?_, fun h => funext fun j => h _⟩
  let L := (pairing m x w).comp ((fiber i x).comp a.toLinearMap)
  have e : L = 0 := by
    apply (Pi.basisFun K (Fin V.rank)).ext
    intro j
    rw [Pi.basisFun_apply]
    change m.inner x w (fiber i x (a (Pi.single j 1))) = 0
    rw [← m.symm, show m.inner x (fiber i x (a (Pi.single j 1))) w = 0 from congrFun h j, star_zero]
  have hz : m.inner x w (fiber i x v) = 0 := by
    have H := LinearMap.congr_fun e (a.symm v)
    change m.inner x w (fiber i x (a (a.symm v))) = 0 at H
    rwa [LinearEquiv.apply_symm_apply] at H
  rw [← m.symm, hz, star_zero]

private def addition : V.E x × ↥(normal m i x) →ₗ[K] W.E x :=
  LinearMap.coprod (fiber i x) (normal m i x).subtype

private theorem split (hi : Function.Injective (fiber i x))
    (a : Std K V.rank ≃ₗ[K] V.E x) : Function.Bijective (addition m i x) := by
  have trivial (v : V.E x) (h : (fiber i x v : W.E x) ∈ normal m i x) : v = 0 := by
    apply hi
    rw [map_zero]
    by_contra hn
    have H := m.pos x _ hn
    rw [(mem m i x _).mp h v, map_zero] at H
    exact lt_irrefl _ H
  constructor
  · apply (injective_iff_map_eq_zero _).mpr
    rintro ⟨v,w⟩ h
    change fiber i x v + w.val = 0 at h
    have hv := trivial v (by rw [eq_neg_of_add_eq_zero_left h]; exact (normal m i x).neg_mem w.property)
    subst v
    rw [map_zero,zero_add] at h
    exact Prod.ext rfl (Subtype.ext h)
  · let L := (rows m i x a).comp (fiber i x)
    have hL : Function.Injective L :=
      (injective_iff_map_eq_zero _).mpr fun v hv => trivial v ((rows_zero m i x a _).mp hv)
    intro w
    obtain ⟨v,hv⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      a.symm.finrank_eq).mp hL (rows m i x a w)
    change rows m i x a (fiber i x v) = _ at hv
    refine ⟨(v,⟨w - fiber i x v, (rows_zero m i x a _).mp ?_⟩),?_⟩
    · rw [map_sub,hv,sub_self]
    · exact add_sub_cancel _ _
end


private theorem operatorSmooth {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (L : Y → E →L[ℝ] F) (h : ∀ v, SmoothOnBase T (fun y => L y v) Set.univ) :
    SmoothOnBase T L Set.univ := by
  let b := Module.finBasis ℝ E
  let e : (Fin (Module.finrank ℝ E) → F) ≃ₗ[ℝ] E →L[ℝ] F :=
    (b.constr ℝ).trans LinearMap.toContinuousLinearMap
  intro y hy
  have H : VectorSmoothAt T.smoothStructure.val (fun z j => L z (b j)) y :=
    VectorSmoothAt.pi fun j => h _ y hy
  apply (H.postcomp e.toContinuousLinearEquiv.contDiff).congr
  refine Eventually.of_forall fun z => ?_
  apply ContinuousLinearMap.coe_injective
  exact b.ext fun j => by change (b.constr ℝ) (fun j => L z (b j)) (b j) = L z (b j); rw [Module.Basis.constr_basis]

private def op (L : Std K s →ₗ[K] Std K r × Std K k) :=
  LinearMap.toContinuousLinearMap (L.restrictScalars ℝ)

private theorem inv (L : Std K s →ₗ[K] Std K r × Std K k) (h : Function.Bijective L) :
    (op L).IsInvertible :=
  ⟨((LinearEquiv.ofBijective L h).restrictScalars ℝ).toContinuousLinearEquiv, rfl⟩

private theorem localChart (A : Lift S V) (j : A.index) (U : Set X)
    (hu : ∀ z : U, z.val ∈ A.B.baseSet j) :
    ∃ a : ∀ z : U, Std K V.rank ≃ₗ[K] V.E z.val,
      ∀ {d : ℕ} {Z : Type} [TopologicalSpace Z] (R : Manifold d .euclidean Z)
        (p : Z → U), IsSmooth R S (fun y => (p y).val) →
        ∀ v : Z → Std K V.rank, SmoothOnBase R v Set.univ ↔
          Plot A R (fun y => ⟨(p y).val,a (p y) (v y)⟩) := by
  choose b hb using fun z : U => A.adapted j z.val (hu z)
  refine ⟨fun z => (b z).symm, ?_⟩
  intro d Z _ R p hp v
  let f := fun y => A.total.symm ⟨(p y).val,(b (p y)).symm (v y)⟩
  have hf (y) : f y = ⟨(p y).val,(A.e _).symm ((b (p y)).symm (v y))⟩ := by
    apply A.total.injective
    unfold f
    rw [Homeomorph.apply_symm_apply,A.over,AddEquiv.apply_symm_apply]
  have hc (y) : (A.B.trivialization j (f y)).2 = A.model.symm (v y) := by
    rw [hf]
    apply A.model.injective
    rw [← hb, AddEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
  constructor
  · intro h y
    apply SmoothManifolds.Frames.smoothAt_from_trivialization A.B R.smoothStructure.property.1
      (f := f) j (hu (p y)) (hp y) (VectorSmoothAt.postcomp (h y trivial)
        A.model.symm.toContinuousLinearEquiv.contDiff) _ (Eventually.of_forall hc)
    intro z
    rw [hf]
  · intro h y _
    have H : VectorSmoothAt R.smoothStructure.val (fun z => (A.B.trivialization j (f z)).2) y := by
      apply VectorSmoothAt.comp (g := f) (f := fun q => (A.B.trivialization j q).2)
        A.B.totalManifold.smoothStructure.property.1.1 _ (h y)
      apply SmoothManifolds.Frames.trivializationCoordinates_smoothAt
      rw [hf]
      exact hu _
    apply (H.postcomp A.model.toContinuousLinearEquiv.contDiff).congr
    exact Eventually.of_forall fun z => by change A.model _ = _; rw [hc,LinearEquiv.apply_symm_apply]

private theorem completeRows (m : W.Metric) (i : V.MapOver W (ContinuousMap.id X)) (x : X)
    (hi : Function.Injective (fiber i x)) (a : Std K V.rank ≃ₗ[K] V.E x)
    (b : Std K W.rank ≃ₗ[K] W.E x) :
    ∃ c : Std K W.rank →ₗ[K] Std K (W.rank - V.rank),
      Function.Bijective (((rows m i x a).comp b.toLinearMap).prod c) := by
  let N := normal m i x
  have dim := (LinearEquiv.ofBijective _ (split m i x hi a)).finrank_eq
  rw [Module.finrank_prod, ← a.finrank_eq, ← b.finrank_eq] at dim
  simp only [Std,Module.finrank_pi,Fintype.card_fin] at dim
  let e : N ≃ₗ[K] Std K (W.rank - V.rank) :=
    LinearEquiv.ofFinrankEq _ _ (by
      simp only [Std,Module.finrank_pi,Fintype.card_fin]
      unfold N
      omega)
  obtain ⟨g,hg⟩ := e.toLinearMap.exists_extend
  let c := g.comp b.toLinearMap
  let L := ((rows m i x a).comp b.toLinearMap).prod c
  have hinj : Function.Injective L := by
    apply (injective_iff_map_eq_zero L).mpr
    intro v h
    let w : N := ⟨b v,(rows_zero m i x a _).mp (congrArg Prod.fst h)⟩
    have hw : e w = 0 := (LinearMap.congr_fun hg w).symm.trans (congrArg Prod.snd h)
    have hz := (map_eq_zero_iff e e.injective).mp hw
    apply b.injective
    rw [map_zero]
    exact congrArg Subtype.val hz
  have hd : Module.finrank K (Std K W.rank) =
      Module.finrank K (Std K V.rank × Std K (W.rank - V.rank)) := by
    simp only [Module.finrank_prod,Std,Module.finrank_pi,Fintype.card_fin]
    omega
  exact ⟨c,hinj,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd).mp hinj⟩

private theorem kernelChart (m : W.Metric) (i : V.MapOver W (ContinuousMap.id X)) (x : X)
    (a : Std K V.rank ≃ₗ[K] V.E x) (b : Std K W.rank ≃ₗ[K] W.E x)
    (c : Std K W.rank →ₗ[K] Std K k)
    (h : Function.Bijective (((rows m i x a).comp b.toLinearMap).prod c)) :
    ∃ e : Std K k ≃ₗ[K] ↥(normal m i x), ∀ v,
      (((rows m i x a).comp b.toLinearMap).prod c) (b.symm (e v).val) = (0,v) := by
  let L := ((rows m i x a).comp b.toLinearMap).prod c
  let d := (c.comp b.symm.toLinearMap).comp (normal m i x).subtype
  have eq (w : normal m i x) : L (b.symm w.val) = (0,d w) := by
    refine Prod.ext ?_ rfl
    change rows m i x a (b (b.symm w.val)) = 0
    rw [LinearEquiv.apply_symm_apply,rows_zero]
    exact w.property
  have hd : Function.Bijective d := by
    constructor
    · intro w u hw
      exact Subtype.ext (b.symm.injective (h.1 ((eq w).trans (by rw [hw,eq u]))))
    · intro v
      obtain ⟨z,hz⟩ := h.2 (0,v)
      refine ⟨⟨b z,(rows_zero m i x a _).mp (congrArg Prod.fst hz)⟩,?_⟩
      change c (b.symm (b z)) = v
      rw [LinearEquiv.symm_apply_apply]
      exact congrArg Prod.snd hz
  let e := LinearEquiv.ofBijective d hd
  exact ⟨e.symm,fun v => (eq _).trans (Prod.ext rfl (e.apply_symm_apply v))⟩

private theorem solveSmooth (L : Y → Std K s →L[ℝ] Std K r × Std K k)
    (hL : SmoothOnBase T L Set.univ) (hi : ∀ y, (L y).IsInvertible)
    (v : Y → Std K k) (w : Y → Std K s) (hw : ∀ y, L y (w y) = (0,v y)) :
    SmoothOnBase T v Set.univ ↔ SmoothOnBase T w Set.univ := by
  constructor
  · intro hv y hy
    have h : VectorSmoothAt T.smoothStructure.val (fun z => ((0 : Std K r), v z)) y :=
      (VectorSmoothAt.const _ _ _).prod (hv y hy)
    apply ((VectorSmoothAt.inverse (hL y hy) (hi y)).clm_apply h).congr
    refine Eventually.of_forall fun z => ?_
    change (L z).inverse (0,v z) = w z
    obtain ⟨e,he⟩ := hi z
    rw [← hw,← he,ContinuousLinearMap.inverse_equiv]
    exact e.symm_apply_apply _
  · intro h y hy
    apply ((VectorSmoothAt.clm_apply (hL y hy) (h y hy)).postcomp contDiff_snd).congr
    exact Eventually.of_forall fun z => congrArg Prod.snd (hw z)

private theorem carry {A : Lift S V} {D : Lift S W} {i : V.MapOver W (ContinuousMap.id X)}
    (h : Carries A D (fun z => ⟨z.1,i.linear z.1 z.2⟩)) (p : Y → X) (u : ∀ y, V.E (p y))
    (hu : Plot A T (fun y => ⟨p y,u y⟩)) :
    Plot D T (fun y => ⟨p y,fiber i (p y) (u y)⟩) := by
  unfold Plot at hu ⊢
  unfold Carries at h
  have H := SmoothManifolds.manifoldContDiff_comp _ _ _ _ A.B.totalManifold.smoothStructure.property.1.1
    _ _ hu h
  let g : V.Total → W.Total := fun z => ⟨z.1,i.linear z.1 z.2⟩
  let w : Y → V.Total := fun y => ⟨p y,u y⟩
  have eq : (D.total.symm ∘ g ∘ A.total) ∘ (A.total.symm ∘ w) = D.total.symm ∘ g ∘ w := by
    funext y
    change D.total.symm (g (A.total (A.total.symm (w y)))) = _
    rw [Homeomorph.apply_symm_apply]
    rfl
  rw [eq] at H
  exact H

set_option maxHeartbeats 1000000 in
theorem result : statement := by
  intro K _ n X _ S V W A D m _hm pair i hi hmap
  refine ⟨W.rank - V.rank,normal m i,?_,fun x v w => (mem m i x _).mp w.property v,?_⟩
  · intro x
    obtain ⟨j,hj⟩ := A.B.covers x
    obtain ⟨a,_⟩ := A.adapted j x hj
    exact split m i x (hi x) a.symm
  intro x
  obtain ⟨j,hj⟩ := A.B.covers x
  obtain ⟨l,hl⟩ := D.B.covers x
  let U := A.B.baseSet j ∩ D.B.baseSet l
  have ho : IsOpen U := IsOpen.inter
    (A.B.trivialization_baseSet j ▸ (A.B.trivialization j).open_baseSet)
    (D.B.trivialization_baseSet l ▸ (D.B.trivialization l).open_baseSet)
  let o : U := ⟨x,hj,hl⟩
  obtain ⟨a,ha⟩ := localChart A j U (fun z => z.property.1)
  obtain ⟨b,hb⟩ := localChart D l U (fun z => z.property.2)
  obtain ⟨c,hc⟩ := completeRows m i x (hi x) (a o) (b o)
  let L := fun z : U => ((rows m i z.val (a z)).comp (b z).toLinearMap).prod c
  have smoothL : ∀ {d : ℕ} {Z : Type} [TopologicalSpace Z] (R : Manifold d .euclidean Z)
      (p : Z → U), IsSmooth R S (fun y => (p y).val) →
      SmoothOnBase R (fun y => op (L (p y))) Set.univ := by
    intro d Z _ R p hp
    apply operatorSmooth
    intro v y hy
    have H : VectorSmoothAt R.smoothStructure.val
        (fun z => rows m i (p z).val (a (p z)) (b (p z) v)) y := by
      apply VectorSmoothAt.pi
      intro q
      let u := fun z => a (p z) (Pi.single q 1)
      have hu := (ha R p hp (fun _ => Pi.single q 1)).mp (fun z _ => VectorSmoothAt.const _ _ _)
      have hv := (hb R p hp (fun _ => v)).mp (fun z _ => VectorSmoothAt.const _ _ _)
      exact pair R (fun z => (p z).val) _ _ (carry (i := i) hmap _ u hu) hv y hy
    exact H.prod (VectorSmoothAt.const _ (c v) y)
  obtain ⟨R,_,_,hR⟩ := SmoothManifolds.exists_openSubset_smoothManifold S U ho
  have cont : Continuous (fun z => op (L z)) :=
    continuous_iff_continuousAt.mpr fun z => (smoothL R id hR z trivial).1
  let G := {z : U | (op (L z)).IsInvertible}
  have hg : IsOpen G := ContinuousLinearMap.isOpen_setOfPred_isInvertible.preimage cont
  let O : Set X := Subtype.val '' G
  let p : O → U := fun z => ⟨z.val,by
    obtain ⟨w,_,hw⟩ := z.property
    rw [← hw]
    exact w.property⟩
  have good (z : O) : (op (L (p z))).IsInvertible := by
    obtain ⟨w,hw,e⟩ := z.property
    rw [show p z = w from Subtype.ext e.symm]
    exact hw
  choose e he using fun z : O => kernelChart m i z.val (a (p z)) (b (p z)) c (good z).bijective
  refine ⟨O,ho.isOpenMap_subtype_val G hg,⟨o,inv (L o) hc,rfl⟩,e,?_⟩
  intro t Y _ T f hf v
  let w := fun y => (b (p (f y))).symm (e (f y) (v y)).val
  have H := solveSmooth (T := T) (fun y => op (L (p (f y)))) (smoothL T (p ∘ f) hf)
    (fun y => good (f y)) v w (fun y => he (f y) (v y))
  refine H.trans ?_
  have B := hb T (p ∘ f) hf w
  simpa only [w,Function.comp_apply,LinearEquiv.apply_symm_apply] using B

end JointTopology.Bundles.FrameOrthogonalCharts
