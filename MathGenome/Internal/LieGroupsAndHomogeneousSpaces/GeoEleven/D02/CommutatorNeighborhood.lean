import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D02.CommutatorNeighborhood
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C01.TranslationCalculus
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C01.Adjoint
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv

open Set Filter
open scoped ContDiff Manifold Topology BigOperators commutatorElement
open Specs.GeoEleven.CommutatorNeighborhood

namespace GeoEleven

def commutatorProduct : commutatorProductType := @commutatorProductValue

section Derivative

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Group G] [TopologicalSpace G] [T2Space G] [SecondCountableTopology G]
  [ChartedSpace E G] [LieGroup 𝓘(ℝ, E) ∞ G]

local notation "IG" => 𝓘(ℝ, E)
local notation "Iπ(" m ")" => ModelWithCorners.pi (fun _ : Fin m => IG)

private theorem mfderiv_mul_of_one {V H M : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [TopologicalSpace H]
    [TopologicalSpace M] [ChartedSpace H M] {J : ModelWithCorners ℝ V H}
    {f g : M → G} {x : M}
    (hf : MDifferentiableAt J IG f x) (hg : MDifferentiableAt J IG g x)
    (hf₁ : f x = 1) (hg₁ : g x = 1) (X : TangentSpace J x) :
    (mfderiv J IG (fun y => f y * g y) x X : E) =
      (show E from mfderiv J IG f x X) + (show E from mfderiv J IG g x X) := by
  have h := mfderiv_comp_apply_of_eq x
    ((contMDiff_mul IG ∞).mdifferentiableAt (by simp) (x := ((1, 1) : G × G)))
    (hf.prodMk hg) (Prod.ext hf₁ hg₁) X
  rw [mfderiv_prodMk hf hg] at h
  exact h.trans (mfderiv_mul_one_apply (E := E) (G := G) _ _)

omit [FiniteDimensional ℝ E] [T2Space G] [SecondCountableTopology G] in
private theorem contMDiff_commutator (k : G) :
    ContMDiff IG IG ∞ (fun x : G => ⁅x, k⁆) := by
  simp only [commutatorElement_def]
  exact ((contMDiff_id.mul contMDiff_const).mul (contMDiff_inv IG ∞)).mul contMDiff_const

private theorem mfderiv_commutator_one (k : G) (X : E) :
    (mfderiv IG IG (fun x : G => ⁅x, k⁆) 1 X : E) =
      X - adjointLinear (E := E) k X := by
  let invG : G → G := fun x => x⁻¹
  let c : G → G := conjugation k
  have hc : ContMDiff IG IG ∞ c :=
    (contMDiff_const.mul contMDiff_id).mul contMDiff_const
  have hi := (contMDiff_inv IG ∞).mdifferentiableAt (x := (1 : G)) (by simp)
  have hcomp : MDifferentiableAt IG IG (c ∘ invG) 1 :=
    (hc.mdifferentiableAt (by simp)).comp _ hi
  have hconj : c (invG 1) = 1 := by simp [c, invG, conjugation]
  have heq : (fun x : G => ⁅x, k⁆) = fun x : G => id x * (c ∘ invG) x := by
    funext x
    simp [c, invG, conjugation, commutatorElement_def, mul_assoc]
  have hmul := mfderiv_mul_of_one mdifferentiableAt_id hcomp rfl hconj X
  have hchain := mfderiv_comp_apply_of_eq (1 : G) (hc.mdifferentiableAt (by simp)) hi
    (show invG 1 = 1 from inv_one) X
  have hid : (show E from mfderiv IG IG id (1 : G) X) = X :=
    congrArg (fun L : E →L[ℝ] E => L X) mfderiv_id
  have hinv : (show E from mfderiv IG IG invG 1 X) = -X :=
    congrArg (fun L : E →L[ℝ] E => L X) (mfderiv_inv_one (E := E) (G := G))
  have hcomp' : (show E from mfderiv IG IG (c ∘ invG) 1 X) =
      adjointLinear (E := E) k (-X) :=
    hchain.trans (congrArg (adjointLinear (E := E) k) hinv)
  exact (congrArg (fun f : G → G => (show E from mfderiv IG IG f 1 X)) heq).trans
    (hmul.trans ((congrArg₂ (· + ·) hid hcomp').trans
      ((congrArg (X + ·) (map_neg (adjointLinear (E := E) k) X)).trans
        (sub_eq_add_neg _ _).symm)))

omit [FiniteDimensional ℝ E] in
private theorem range_modelPi (m : ℕ) :
    range (ModelWithCorners.pi (fun _ : Fin m => IG)) = univ := by
  exact range_eq_univ.mpr fun z => ⟨z, rfl⟩

omit [FiniteDimensional ℝ E] [Group G] [T2Space G] [SecondCountableTopology G]
  [LieGroup IG ∞ G] in
private theorem mfderiv_eval {m : ℕ} (a : Fin m → G) (i : Fin m) (X : Fin m → E) :
    (mfderiv Iπ(m) IG (fun z : Fin m → G => z i) a X : E) = X i := by
  let J := ModelWithCorners.pi (fun _ : Fin m => IG)
  let p : (Fin m → G) → G := fun z => z i
  let D : (Fin m → E) →L[ℝ] E := ContinuousLinearMap.proj i
  have htarget : (extChartAt IG (a i)).target ∈ 𝓝 (extChartAt IG (a i) (a i)) := by
    have h := extChartAt_target_eventuallyEqSet (I := 𝓘(ℝ, E)) (x := a i)
    rw [ModelWithCorners.range_eq_univ, eventuallyEqSet_univ] at h
    exact h
  have hz : ∀ᶠ z in 𝓝 (extChartAt J a a), z i ∈ (extChartAt IG (a i)).target := by
    apply (continuous_apply i).continuousAt.preimage_mem_nhds
    exact htarget
  have heq : writtenInExtChartAt J IG a p =ᶠ[𝓝 (extChartAt J a a)] D := by
    filter_upwards [hz] with z hz
    change extChartAt IG (a i) ((extChartAt IG (a i)).symm (z i)) = z i
    exact (extChartAt IG (a i)).right_inv hz
  have hd := (D.hasFDerivAt (x := extChartAt J a a)).congr_of_eventuallyEq heq
  have hp := (mdifferentiableAt_apply (Ii := fun _ : Fin m => IG) (i := i) (x := a))
  have h := hp.mfderiv_abuse
  rw [show range J = univ from range_modelPi m, fderivWithin_univ, hd.fderiv] at h
  exact congrArg (fun L : (Fin m → E) →L[ℝ] E => L X) h

private theorem orderedProduct_derivative {V H M : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [TopologicalSpace H]
    [TopologicalSpace M] [ChartedSpace H M] {J : ModelWithCorners ℝ V H}
    {x : M} (X : TangentSpace J x) (n : ℕ) (f : Fin n → M → G)
    (hf : ∀ i, ContMDiff J IG ∞ (f i)) (hf₁ : ∀ i, f i x = 1) :
    let F := fun y => (List.ofFn fun i => f i y).prod
    ContMDiff J IG ∞ F ∧ F x = 1 ∧
      (mfderiv J IG F x X : E) = ∑ i, (show E from mfderiv J IG (f i) x X) := by
  induction n with
  | zero =>
    change ContMDiff J IG ∞ (fun _ : M => (1 : G)) ∧ (1 : G) = 1 ∧ _
    refine ⟨contMDiff_const, rfl, ?_⟩
    change (show E from mfderiv J IG (fun _ : M => (1 : G)) x X) = _
    rw [Fin.sum_univ_zero]
    exact congrArg (fun L : V →L[ℝ] E => L X) mfderiv_const
  | succ n ih =>
    let tail := fun y => (List.ofFn fun i : Fin n => f i.succ y).prod
    obtain ⟨ht, ht₁, htd⟩ := ih (fun i => f i.succ) (fun i => hf i.succ) (fun i => hf₁ i.succ)
    have heq : (fun y => (List.ofFn fun i => f i y).prod) = fun y => f 0 y * tail y := by
      funext y
      rw [List.ofFn_succ, List.prod_cons]
    refine ⟨heq ▸ (hf 0).mul ht, (congrFun heq x).trans ?_, ?_⟩
    · rw [hf₁ 0, show tail x = 1 from ht₁, mul_one]
    · change (show E from mfderiv J IG (fun y => (List.ofFn fun i => f i y).prod) x X) = _
      have hmul := mfderiv_mul_of_one ((hf 0).mdifferentiableAt (by simp))
        (ht.mdifferentiableAt (by simp)) (hf₁ 0) ht₁ X
      exact (congrArg (fun g : M → G => (show E from mfderiv J IG g x X)) heq).trans
        (hmul.trans ((congrArg ((show E from mfderiv J IG (f 0) x X) + ·) htd).trans
          (Fin.sum_univ_succ (fun i => (show E from mfderiv J IG (f i) x X))).symm))

private theorem commutatorProduct_calculus {m : ℕ} (k : Fin m → G) (X : Fin m → E) :
    ContMDiff Iπ(m) IG ∞ (commutatorProductValue k) ∧
      commutatorProductValue k 1 = 1 ∧
      (mfderiv Iπ(m) IG (commutatorProductValue k) (1 : Fin m → G) X : E) =
        ∑ i, (X i - adjointLinear (E := E) (k i) (X i)) := by
  let J := ModelWithCorners.pi (fun _ : Fin m => IG)
  let f (i : Fin m) (z : Fin m → G) := ⁅z i, k i⁆
  have h (i : Fin m) : ContMDiff J IG ∞ (f i) :=
    (contMDiff_commutator (E := E) (k i)).comp
      (contMDiff_apply (Ii := fun _ : Fin m => IG))
  have h₁ (i : Fin m) : f i 1 = 1 := by simp [f, commutatorElement_def]
  obtain ⟨hs, hpoint, hd⟩ := orderedProduct_derivative (J := J) (x := (1 : Fin m → G))
    X m f h h₁
  refine ⟨hs, hpoint, hd.trans (Finset.sum_congr rfl fun i _ => ?_)⟩
  have hsingle := mfderiv_comp_apply_of_eq (1 : Fin m → G)
    ((contMDiff_commutator (E := E) (k i)).mdifferentiableAt (x := (1 : G)) (by simp))
    (mdifferentiableAt_apply (Ii := fun _ : Fin m => IG) (i := i))
    (show (1 : Fin m → G) i = 1 from rfl) X
  exact hsingle.trans ((congrArg (fun v : E => mfderiv IG IG (fun x : G => ⁅x, k i⁆) 1 v)
    (mfderiv_eval (1 : Fin m → G) i X)).trans (mfderiv_commutator_one (k i) (X i)))

theorem mfderiv_commutatorProduct : mfderiv_commutatorProductType := by
  intro E G _ _ _ _ _ _ _ _ _ _ m k X
  exact (commutatorProduct_calculus k X).2.2

end Derivative

section Neighborhood

variable {V E H M G : Type*}
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  [TopologicalSpace G] [ChartedSpace E G]
  {J : ModelWithCorners ℝ V H}

/-- Apply the local surjectivity theorem to the coordinate map, restricting the
source so that all values lie in the chosen target chart. -/
private theorem range_mem_nhds_of_surjective_mfderiv {f : M → G} {x : M}
    (hJ : range J = univ) (hf : ContMDiffAt J 𝓘(ℝ, E) ∞ f x)
    (hr : (mfderiv J 𝓘(ℝ, E) f x).toLinearMap.range = ⊤) :
    range f ∈ 𝓝 (f x) := by
  let : CompleteSpace V := FiniteDimensional.complete ℝ V
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  let a := extChartAt J x
  let b := extChartAt 𝓘(ℝ, E) (f x)
  let F := writtenInExtChartAt J 𝓘(ℝ, E) x f
  have ha : a.symm (a x) = x := a.left_inv (mem_extChartAt_source x)
  have hFa : F (a x) = b (f x) := by
    change b (f (a.symm (a x))) = b (f x)
    rw [ha]
  have hF : ContDiffAt ℝ ∞ F (a x) := by
    have hs := (contMDiffAt_iff.mp hf).2
    rw [hJ, contDiffWithinAt_univ] at hs
    exact hs
  have hD := (hf.mdifferentiableAt (by simp)).mfderiv_abuse
  rw [hJ, fderivWithin_univ] at hD
  have hmap : map F (𝓝 (a x)) = 𝓝 (b (f x)) := by
    rw [← hFa]
    exact (hF.hasStrictFDerivAt (by simp)).map_nhds_eq_of_surj
      (show (fderiv ℝ F (a x)).toLinearMap.range = ⊤ from hD ▸ hr)
  have hnear : (fun z => f (a.symm z)) ⁻¹' b.source ∈ 𝓝 (a x) := by
    exact extChartAt_preimage_mem_nhds (I := J)
      (hf.continuousAt.preimage_mem_nhds (extChartAt_source_mem_nhds (I := 𝓘(ℝ, E)) (f x)))
  have hImage : F '' ((fun z => f (a.symm z)) ⁻¹' b.source) ∈ 𝓝 (b (f x)) :=
    hmap ▸ image_mem_map hnear
  refine mem_of_superset (inter_mem (extChartAt_source_mem_nhds (I := 𝓘(ℝ, E)) (f x))
    ((continuousAt_extChartAt (I := 𝓘(ℝ, E)) (f x)).preimage_mem_nhds hImage)) ?_
  rintro y ⟨hy, z, hz, heq⟩
  refine ⟨a.symm z, ?_⟩
  have heq' : b (f (a.symm z)) = b y := heq
  exact b.injOn hz hy heq'

end Neighborhood

theorem commutatorNeighborhood : commutatorNeighborhoodType := by
  classical
  intro E G _ _ _ _ _ _ _ _ _ _ m k hspan
  let J := ModelWithCorners.pi (fun _ : Fin m => 𝓘(ℝ, E))
  let f := commutatorProductValue k
  let D : (Fin m → E) →L[ℝ] E := mfderiv J 𝓘(ℝ, E) f (1 : Fin m → G)
  obtain ⟨hf, hf₁, _⟩ := commutatorProduct_calculus k (0 : Fin m → E)
  have hr : D.toLinearMap.range = ⊤ := by
    apply top_unique
    rw [← hspan]
    refine iSup_le fun i y hy => ?_
    obtain ⟨v, rfl⟩ := hy
    refine ⟨Pi.single i v, ?_⟩
    change (show E from D (Pi.single i v)) =
      (ContinuousLinearMap.id ℝ E - Specs.GeoEleven.Adjoint.adjointLinearValue (E := E)
        (k i) : E →L[ℝ] E) v
    rw [show (D (Pi.single i v) : E) =
        ∑ j, ((Pi.single i v : Fin m → E) j -
          Specs.GeoEleven.Adjoint.adjointLinearValue (E := E) (k j) ((Pi.single i v : Fin m → E) j)) from
      mfderiv_commutatorProduct k (Pi.single i v)]
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji
      simp [Pi.single_eq_of_ne hji]
    · simp
  have hImage : range f ∈ 𝓝 (1 : G) :=
    hf₁ ▸ range_mem_nhds_of_surjective_mfderiv (range_modelPi m) hf.contMDiffAt hr
  refine ⟨hImage, mem_of_superset hImage ?_⟩
  rintro y ⟨x, rfl⟩
  change (List.ofFn fun i => ⁅x i, k i⁆).prod ∈ commutator G
  refine list_prod_mem fun z hz => ?_
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hz
  exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)

end GeoEleven
