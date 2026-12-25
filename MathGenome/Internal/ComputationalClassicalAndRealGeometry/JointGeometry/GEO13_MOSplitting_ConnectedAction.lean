import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_MOSplitting_ConnectedAction
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.RingTheory.Coalgebra.CoassocSimps

noncomputable section

open CategoryTheory
open scoped DirectSum TensorProduct

namespace JointGeometry.MOSplitting.ConnectedAction

open EM.Specs (ShiftModel ShiftedClass shiftedClassEquiv operationAction)
open MOCoalgebra.Specs (StableModel Grade Total incl TensorDegree inclTensor)
open EMSpaces.Specs (F₂)
open GradedModule (tensorDegree actionTensor)

@[instance_reducible] private def rangeDecomposition {U : ℕ → Type*} [∀ i, AddCommGroup (U i)]
    [∀ i, Module F₂ (U i)] [Module F₂ (⨁ i, U i)]
    (j : ∀ i, U i →ₗ[F₂] (⨁ i, U i))
    (hj : ∀ i x, j i x = DirectSum.of U i x) :
    DirectSum.Decomposition (fun i => (j i).range) := by
  let e (i : ℕ) : U i ≃+ (j i).range :=
    (LinearEquiv.ofInjective (j i) (by
      intro x y h
      exact DirectSum.of_injective i (by simpa only [hj] using h))).toAddEquiv
  let E := DirectSum.map (fun i => (e i).toAddMonoidHom)
  have he : Function.Bijective E :=
    ⟨(DirectSum.map_injective _).mpr (fun i => (e i).injective),
      (DirectSum.map_surjective _).mpr (fun i => (e i).surjective)⟩
  let c := DirectSum.coeAddMonoidHom (fun i => (j i).range)
  have h : c.comp E = AddMonoidHom.id _ := by
    apply DirectSum.addHom_ext
    intro i x
    change c (DirectSum.map _ (DirectSum.of U i x)) = _
    rw [DirectSum.map_of]
    change DirectSum.coeAddMonoidHom (fun i => (j i).range)
      (DirectSum.of (fun i => (j i).range) i (e i x)) = DirectSum.of U i x
    rw [DirectSum.coeAddMonoidHom_of]
    exact hj i x
  have h' : Function.LeftInverse c E := DFunLike.congr_fun h
  apply DirectSum.IsInternal.chooseDecomposition
  exact
    ⟨(h'.rightInverse_of_surjective he.surjective).injective, h'.surjective⟩

private theorem inclTensor_mem (W : StableModel) (q : ℕ) (z : TensorDegree W q) :
    inclTensor W q z ∈ tensorDegree (fun i => (incl W i).range) q := by
  let P := tensorDegree (fun i => (incl W i).range) q
  change inclTensor W q z ∈ P
  induction z using DirectSum.induction_on with
  | zero => exact (map_zero (inclTensor W q)).symm ▸ P.zero_mem
  | add a b ha hb => rw [map_add]; exact P.add_mem ha hb
  | of i z =>
    change inclTensor W q (DirectSum.lof F₂ _ _ i z) ∈ P
    rw [inclTensor, DirectSum.toModule_lof]
    induction z using TensorProduct.inductionOn with
    | add x y hx hy => rw [map_add]; exact P.add_mem hx hy
    | tmul x y =>
      rw [TensorProduct.map_tmul]
      exact Submodule.subset_span ⟨i.val.1, i.val.2, incl W _ x, incl W _ y,
        i.property, ⟨x, rfl⟩, ⟨y, rfl⟩, rfl⟩

private theorem map_mem_tensorDegree {M N : Type*}
    [AddCommGroup M] [Module F₂ M] [AddCommGroup N] [Module F₂ N]
    (f : M →ₗ[F₂] N) (U : ℕ → Submodule F₂ M) (V : ℕ → Submodule F₂ N)
    (hf : ∀ i x, x ∈ U i → f x ∈ V i) (q : ℕ)
    {z : M ⊗[F₂] M} (hz : z ∈ tensorDegree U q) :
    TensorProduct.map f f z ∈ tensorDegree V q := by
  induction hz using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨i, j, x, y, h, hx, hy, rfl⟩ := hz
    rw [TensorProduct.map_tmul]
    exact Submodule.subset_span ⟨i, j, f x, f y, h, hf i x hx, hf j y hy, rfl⟩
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | smul c x _ hx => rw [map_smul]; exact Submodule.smul_mem _ c hx

private theorem stableAction_add_orbit (W : StableModel) (S : ShiftModel.{0}) (p : ℕ)
    (a b : OpGrade S W.D p) :
    stableAction W S p 0 (@Add.add _ (stableAddGroup W S p).toAdd a b) W.u =
      stableAction W S p 0 a W.u + stableAction W S p 0 b W.u := by
  letI := W.preadditive
  letI := S.shift
  let x := shiftedClassEquiv S W.D W.E 0 W.u
  let e := ShiftedHom.homEquiv (X := Spectra.Specs.stableLocalization.obj W.E)
    (Y := Spectra.Specs.stableLocalization.obj (EM.Specs.spectrum W.D)) (0 : ℤ) rfl
  let x₀ := e.symm x
  have hx : x = ShiftedHom.mk₀ (0 : ℤ) rfl x₀ := (e.apply_symm_apply x).symm
  have hcast {d : ℤ} (hd : (p : ℤ) + 0 = d) (g : OpGrade S W.D p) :
      cast (congrArg (ShiftedClass S W.D W.E) hd)
        (operationAction S W.D g x) = x.comp g hd := by
    subst d
    rfl
  have h (g : OpGrade S W.D p) :
      stableAction W S p 0 g W.u =
        (shiftedClassEquiv S W.D W.E p).symm (x₀ ≫ g) := by
    unfold stableAction
    change (shiftedClassEquiv S W.D W.E p).symm
      (cast (congrArg (ShiftedClass S W.D W.E) (add_zero (p : ℤ)))
        (operationAction S W.D g x)) = _
    rw [hcast (add_zero _), hx, ShiftedHom.mk₀_comp]
  let k := (S.comparison p (EM.Specs.spectrum W.D)).inv
  simp only [h]
  change (x₀ ≫ (a + b)) ≫ k = ((x₀ ≫ a) ≫ k) + ((x₀ ≫ b) ≫ k)
  rw [Preadditive.comp_add, Preadditive.add_comp]

section Algebra

variable {B M : Type*} [Ring B] [Bialgebra F₂ B] [AddCommGroup M] [Module F₂ M]

private def tensorEnd (act : B →ₐ[F₂] Module.End F₂ M) :
    (B ⊗[F₂] B) →ₗ[F₂] Module.End F₂ (M ⊗[F₂] M) :=
  (Module.endTensorEndAlgHom (R := F₂) (S := F₂) (A := F₂)).toLinearMap ∘ₗ
    (Algebra.TensorProduct.map act act).toLinearMap

private theorem tensorEnd_apply (act : B →ₐ[F₂] Module.End F₂ M)
    (t : B ⊗[F₂] B) (s : M ⊗[F₂] M) :
    letI : Module B M := Module.compHom _ act.toRingHom
    letI : IsScalarTower F₂ B M := IsScalarTower.of_algebraMap_smul (A := B)
      (fun c x => show act (algebraMap F₂ B c) x = c • x by rw [AlgHom.commutes]; rfl)
    tensorEnd act t s = TensorProduct.map actionTensor actionTensor
      (TensorProduct.tensorTensorTensorComm F₂ B B M M (t ⊗ₜ[F₂] s)) := by
  letI : Module B M := Module.compHom _ act.toRingHom
  letI : IsScalarTower F₂ B M := IsScalarTower.of_algebraMap_smul (A := B)
    (fun c x => show act (algebraMap F₂ B c) x = c • x by rw [AlgHom.commutes]; rfl)
  let comm := (TensorProduct.tensorTensorTensorComm F₂ B B M M).toLinearMap
  let prod := TensorProduct.map (actionTensor (A := B) (M := M)) (actionTensor (A := B) (M := M))
  let k := prod ∘ₗ comm
  have eq₁ (x y : B) (m n : M) :
      tensorEnd act (x ⊗ₜ[F₂] y) (m ⊗ₜ[F₂] n) =
        k ((x ⊗ₜ[F₂] y) ⊗ₜ[F₂] (m ⊗ₜ[F₂] n)) := rfl
  change tensorEnd act t s = k (t ⊗ₜ[F₂] s)
  induction t using TensorProduct.inductionOn with
  | add t t' ht ht' => simp only [map_add, LinearMap.add_apply, TensorProduct.add_tmul, ht, ht']
  | tmul x y =>
    induction s using TensorProduct.inductionOn with
    | add s s' hs hs' => simp only [map_add, TensorProduct.tmul_add, hs, hs']
    | tmul m n => exact eq₁ x y m n

private theorem tensorEnd_orbit (act : B →ₐ[F₂] Module.End F₂ M) (u : M)
    (t : B ⊗[F₂] B) :
    tensorEnd act t (u ⊗ₜ[F₂] u) =
      TensorProduct.map ((LinearMap.applyₗ (R := F₂) u).comp act.toLinearMap)
        ((LinearMap.applyₗ (R := F₂) u).comp act.toLinearMap) t := by
  induction t using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]
  | tmul x y => rfl

end Algebra

private theorem counit_of_split_comul {B M : Type*}
    [AddCommGroup B] [Module F₂ B] [Coalgebra F₂ B]
    [AddCommGroup M] [Module F₂ M] [Coalgebra F₂ M]
    (f : B →ₗ[F₂] M) (r : M →ₗ[F₂] B) (hr : r.comp f = LinearMap.id)
    (h : ∀ a, Coalgebra.comul (f a) = TensorProduct.map f f (Coalgebra.comul a))
    (a : B) : Coalgebra.counit (R := F₂) (f a) = Coalgebra.counit a := by
  let εB := Coalgebra.counit (R := F₂) (A := B)
  let εM := Coalgebra.counit (R := F₂) (A := M)
  let φ := εM.comp f
  have hl := Coalgebra.rTensor_counit_comul (R := F₂) (f a)
  rw [h, LinearMap.rTensor_def, TensorProduct.map_map, LinearMap.id_comp] at hl
  have hl' := congrArg (TensorProduct.map (LinearMap.id : F₂ →ₗ[F₂] F₂) (εB.comp r)) hl
  simp only [TensorProduct.map_map, LinearMap.id_comp, LinearMap.comp_assoc, hr,
    LinearMap.comp_id, TensorProduct.map_tmul, LinearMap.id_apply, LinearMap.comp_apply] at hl'
  rw [show r (f a) = a from DFunLike.congr_fun hr a] at hl'
  have ht := Coalgebra.lTensor_counit_comul (R := F₂) a
  have ht' := congrArg (TensorProduct.map φ (LinearMap.id : F₂ →ₗ[F₂] F₂)) ht
  simp only [LinearMap.lTensor_def, TensorProduct.map_map, LinearMap.comp_id,
    LinearMap.id_comp, TensorProduct.map_tmul, LinearMap.id_apply] at ht'
  have he : (1 : F₂) ⊗ₜ[F₂] εB a = φ a ⊗ₜ[F₂] (1 : F₂) := hl'.symm.trans ht'
  change φ a = εB a
  simpa using congrArg (TensorProduct.lid F₂ F₂) he.symm

set_option maxHeartbeats 1600000 in
theorem connectedActionOfOrbit : Expected.connectedActionOfOrbit := by
  unfold Expected.connectedActionOfOrbit
  intro W S G V g B b C act Δ ι scalar j Agrade Mgrade u
    hunit hmul hact hdiag hΔ hε hMzero huε huΔ hAzero hinj
  letI : Ring B := opRing S W
  letI : Module F₂ B := Algebra.toModule
  letI : SMul F₂ B := Algebra.toSMul
  letI : Module B (Total W) := Module.compHom _ act.toRingHom
  letI : IsScalarTower F₂ B (Total W) := IsScalarTower.of_algebraMap_smul (A := B)
    (fun c x => show act (algebraMap F₂ B c) x = c • x by rw [AlgHom.commutes]; rfl)
  let f : B →ₗ[F₂] Total W := (LinearMap.applyₗ (R := F₂) u).comp act.toLinearMap
  have hf (i : ℕ) (a : OpGrade S W.D i) :
      f (j i a) = incl W i (stableAction W S i 0 a W.u) := hact i 0 a W.u
  let fᵢ (i : ℕ) : OpGrade S W.D i →ₗ[F₂] Grade W i :=
    (DirectSum.component F₂ ℕ (Grade W) i).comp (f.comp (j i))
  have hfᵢ (i : ℕ) (a : OpGrade S W.D i) : fᵢ i a = stableAction W S i 0 a W.u := by
    change DirectSum.component F₂ ℕ (Grade W) i (f (j i a)) = _
    rw [hf]
    exact DirectSum.component.lof_self F₂ i _
  let rᵢ (i : ℕ) := (fᵢ i).leftInverse
  have hrᵢ (i : ℕ) (a : OpGrade S W.D i) : rᵢ i (fᵢ i a) = a :=
    LinearMap.leftInverse_apply_of_inj (LinearMap.ker_eq_bot.mpr
      (by simpa only [Function.Injective, hfᵢ] using hinj i)) a
  let r : Total W →ₗ[F₂] B := DirectSum.toModule F₂ ℕ B (fun i => (j i).comp (rᵢ i))
  have hr (i : ℕ) (x : Grade W i) : r (incl W i x) = j i (rᵢ i x) :=
    DirectSum.toModule_lof F₂ i x
  have hrf : r.comp f = LinearMap.id := by
    apply LinearMap.toAddMonoidHom_injective
    apply DirectSum.addHom_ext
    intro i a
    change r (f (j i a)) = j i a
    rw [hf, hr, ← hfᵢ, hrᵢ]
  have hfinj : Function.Injective f := (show Function.LeftInverse r f from
    fun a => DFunLike.congr_fun hrf a).injective
  have hfΔ (a : B) : C.comul (f a) = TensorProduct.map f f (Coalgebra.comul a) := by
    change C.comul (act a u) = _
    rw [hdiag, huΔ]
    exact tensorEnd_orbit act u (Coalgebra.comul a)
  have hMg (i : ℕ) (x : Total W) (hx : x ∈ Mgrade i) :
      C.comul x ∈ tensorDegree Mgrade i := by
    obtain ⟨x, rfl⟩ := hx
    rw [hΔ]
    exact inclTensor_mem W i _
  have hAg (i : ℕ) (a : B) (ha : a ∈ Agrade i) :
      Coalgebra.comul (R := F₂) a ∈ tensorDegree Agrade i := by
    have hm : f a ∈ Mgrade i := by
      obtain ⟨a, rfl⟩ := ha
      exact ⟨_, (hf i a).symm⟩
    have hz := map_mem_tensorDegree r Mgrade Agrade (fun k y hy => by
      obtain ⟨y, rfl⟩ := hy
      exact ⟨_, (hr k y).symm⟩) i (hMg i (f a) hm)
    rwa [hfΔ, TensorProduct.map_map, hrf, TensorProduct.map_id, LinearMap.id_apply] at hz
  have hMε (i : ℕ) (hi : 0 < i) (x : Total W) (hx : x ∈ Mgrade i) :
      C.counit x = 0 := by
    obtain ⟨x, rfl⟩ := hx
    cases i with
    | zero => omega
    | succ i => exact hε i x
  refine ⟨⟨?_⟩, ⟨rangeDecomposition (incl W) (fun _ _ => rfl)⟩, ?_, hfinj, ?_⟩
  · exact { rangeDecomposition j (fun _ _ => rfl) with
      one_mem := ⟨_, hunit⟩
      mul_mem := by
        rintro i k a d ⟨a, rfl⟩ ⟨d, rfl⟩
        exact ⟨_, hmul i k a d⟩ }
  · refine ⟨hAzero, ?_, ⟨W.u, rfl⟩, huε, huΔ, ?_, hMε, hAg, hMg, ?_, ?_⟩
    · rintro x ⟨x, rfl⟩
      obtain ⟨c, rfl⟩ := hMzero x
      exact ⟨c, map_smul (incl W 0) c W.u⟩
    · intro i hi a ha
      rw [← counit_of_split_comul f r hrf hfΔ]
      obtain ⟨a, rfl⟩ := ha
      rw [hf]
      exact hMε i hi _ ⟨_, rfl⟩
    · rintro i k a ⟨a, rfl⟩ m ⟨x, rfl⟩
      exact ⟨_, (hact i k a x).symm⟩
    · intro a m
      exact (hdiag a m).trans (tensorEnd_apply act _ _)
  · intro i
    let e : OpGrade S W.D i ≃ Agrade i := (LinearEquiv.ofInjective (j i)
      (fun _ _ h => DirectSum.of_injective i h)).toEquiv
    letI : Add (OpGrade S W.D i) := (stableAddGroup W S i).toAdd
    refine ⟨{ toEquiv := e, map_add' := ?_ }, fun _ => rfl⟩
    intro a d
    apply Subtype.ext
    change j i (@Add.add _ (stableAddGroup W S i).toAdd a d) = j i a + j i d
    apply hfinj
    rw [map_add, hf, hf, hf, stableAction_add_orbit, map_add]

end JointGeometry.MOSplitting.ConnectedAction
