import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.ParabolicMetricConnection
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.SchauderBundle
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
noncomputable section
open scoped Manifold ContDiff Topology
open Set Filter
namespace IndexGeometry.GEO12.Parabolic.Reference
open Geometry Systems Localization.Bundle
variable {M : Manifold} {K : Type} [RCLike K] {E : SmoothBundle M K}

private abbrev Sm {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (f : M → V) (x : M) := ContMDiffAt M.model 𝓘(ℝ,V) ∞ f x

private lemma times {f g : M → K} {x : M} (hf : Sm (M:=M) f x) (hg : Sm (M:=M) g x) :
    Sm (M:=M) (fun y => f y * g y) x :=
  (show ContDiff ℝ ∞ (fun p : K × K => p.1 * p.2) by fun_prop).contMDiff.contMDiffAt.comp x
    (hf.prodMk_space hg)

private lemma conjugate {f : M → K} {x : M} (hf : Sm (M:=M) f x) :
    Sm (M:=M) (fun y => star (f y)) x :=
  (RCLike.conjCLE (K:=K)).contDiff.contMDiff.contMDiffAt.comp x hf

variable (G : Background E)
private abbrev J := Fin G.atlas.count × Fin E.rank
private def emb (x : M) : E.fiber x →ₗ[K] (J G → K) where
  toFun z j := (G.atlas.cut j.1 x : K) * E.coord (G.atlas.center j.1) x z j.2
  map_add' u v := by ext; simp [mul_add]
  map_smul' c u := by ext; simp; ring

private def read (s : Sec E) (j : J G) (x : M) := emb G x (s x) j

private lemma regular {U : Set M} (ho : IsOpen U) {s : Sec E} (hs : E.SectionOn U s)
    {x : M} (hx : x ∈ U) (j : J G) : Sm (M:=M) (read G s j) x := by
  by_cases ht : x ∈ tsupport (G.atlas.cut j.1)
  · have hp := (G.atlas.subordinate j.1 ht).2
    have hc : Sm (M:=M) (fun y => (G.atlas.cut j.1 y : K)) x :=
      (RCLike.ofRealCLM (K:=K)).contDiff.contMDiff.contMDiffAt.comp x
        ((G.atlas.smooth j.1).contMDiffAt (univ_mem))
    exact times hc ((hs _ j.2).contMDiffAt ((ho.inter (E.opened _)).mem_nhds ⟨hx,hp⟩))
  · apply (contMDiffAt_const (c := (0 : K))).congr_of_eventuallyEq
    filter_upwards [(isClosed_tsupport (G.atlas.cut j.1)).isOpen_compl.mem_nhds ht] with y hy
    simp [read, emb, image_eq_zero_of_notMem_tsupport hy]

variable {ι : Type} [Fintype ι]
private def dot (z w : ι → K) := ∑ j, z j * star (w j)
private lemma flipDot (z w : ι → K) : dot w z = star (dot z w) := by
  simp [dot, star_sum, mul_comm]
private lemma dotSmooth {z w : M → ι → K} {x : M}
    (hz : ∀ j, Sm (M:=M) (fun y => z y j) x)
    (hw : ∀ j, Sm (M:=M) (fun y => w y j) x) :
    Sm (M:=M) (fun y => dot (z y) (w y)) x :=
  contMDiffAt_finsetSum (f := fun j y => z y j * star (w y j))
    fun j _ => times (hz j) (conjugate (hw j))

private def metric : E.Metric where
  h x u v := dot (emb G x u) (emb G x v)
  add := by intros; simp [dot, add_mul, Finset.sum_add_distrib]
  linear := by intros; simp [dot, Finset.mul_sum, mul_assoc]
  hermitian := by intros; apply flipDot
  positive := by
    intro x v hv
    obtain ⟨j,hj⟩ : ∃ j, G.atlas.cut j x ≠ 0 := by
      by_contra! he
      simpa [he] using G.atlas.unity x (mem_univ x)
    obtain ⟨i,hi⟩ : ∃ i, E.coord (G.atlas.center j) x v i ≠ 0 := by
      by_contra! he
      exact hv ((E.coord _ x).injective ((funext he).trans (map_zero _).symm))
    have hn : emb G x v (j,i) ≠ 0 := mul_ne_zero (RCLike.ofReal_ne_zero.mpr hj) hi
    have eq (z : K) : RCLike.re (z * star z) = ‖z‖ ^ 2 := by
      change RCLike.re (z * starRingEnd K z) = _
      rw [RCLike.mul_conj, ← RCLike.ofReal_pow, RCLike.ofReal_re]
    simp only [dot, map_sum, eq]
    exact Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨(j,i), Finset.mem_univ _, pow_pos (norm_pos_iff.mpr hn) _⟩
  smooth := by
    intro U ho s t hs ht x hx
    exact (dotSmooth (M:=M) (z:=fun y => emb G y (s y)) (w:=fun y => emb G y (t y))
      (regular G ho hs hx) (regular G ho ht hx)).contMDiffWithinAt

private def tests (a x : M) : (J G → K) →ₗ[K] Vec E where
  toFun z i := dot z (emb G x (unitSection E a i x))
  map_add' := by intros; ext; simp [dot, add_mul, Finset.sum_add_distrib]
  map_smul' := by intros; ext; simp [dot, Finset.mul_sum, mul_assoc]

private lemma allTests (a x : M) {z w : J G → K} (h : tests G a x z = tests G a x w)
    (v : E.fiber x) : dot z (emb G x v) = dot w (emb G x v) := by
  have aux (b : J G → K) :
      dot b (emb G x v) = ∑ i, star (E.coord a x v i) * tests G a x b i := by
    conv_lhs => rw [← reconstruct a x v]
    simp only [map_sum, map_smul, dot, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      star_sum, star_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    change _ = star _ * dot b _
    rw [dot, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [aux, aux w, h]

private def gramMap (a x : M) : Vec E →ₗ[K] Vec E :=
  (tests G a x).comp ((emb G x).comp (E.coord a x).symm.toLinearMap)

private lemma gramBij (a x : M) : Function.Bijective (gramMap G a x) := by
  suffices hi : Function.Injective (gramMap G a x) from
    ⟨hi, LinearMap.injective_iff_surjective.mp hi⟩
  apply (injective_iff_map_eq_zero _).mpr
  intro z hz
  by_contra hn
  let v := (E.coord a x).symm z
  have hp := (metric G).positive x v ((map_ne_zero_iff _ (E.coord a x).symm.injective).mpr hn)
  have he : tests G a x (emb G x v) = tests G a x 0 := hz.trans (map_zero _).symm
  change 0 < RCLike.re (dot (emb G x v) (emb G x v)) at hp
  rw [allTests G a x he v] at hp
  simp [dot] at hp

private def solve (a x : M) := LinearEquiv.ofBijective (gramMap G a x) (gramBij G a x)
private def back (x : M) : (J G → K) →ₗ[K] E.fiber x :=
  (E.coord x x).symm.toLinearMap.comp ((solve G x x).symm.toLinearMap.comp (tests G x x))

private lemma pairing (x : M) (z : J G → K) (v : E.fiber x) :
    dot (emb G x (back G x z)) (emb G x v) = dot z (emb G x v) :=
  allTests G x x ((solve G x x).apply_symm_apply (tests G x x z)) v

private lemma coordinates (a x : M) (z : J G → K) :
    gramMap G a x (E.coord a x (back G x z)) = tests G a x z := by
  change tests G a x (emb G x ((E.coord a x).symm _)) = _
  rw [LinearEquiv.symm_apply_apply]
  exact funext fun _ => pairing G x z _

private lemma retract (x : M) (v : E.fiber x) : back G x (emb G x v) = v := by
  apply (E.coord x x).injective
  apply (gramBij G x x).1
  rw [coordinates]
  change _ = tests G x x (emb G x ((E.coord x x).symm _))
  rw [LinearEquiv.symm_apply_apply]

private lemma testsSmooth (a : M) {x : M} (ha : x ∈ E.patch a)
    (z : M → J G → K) (hz : ∀ j, Sm (M:=M) (fun y => z y j) x) :
    Sm (M:=M) (fun y => tests G a y (z y)) x := by
  apply contMDiffAt_pi_module_iff.mpr
  intro i
  exact dotSmooth (M:=M) (z:=z) (w:=fun y => emb G y (unitSection E a i y)) hz
    (regular G (E.opened a) (unit_smooth E a i) ha)

private def operator (a x : M) : Vec E →L[ℝ] Vec E :=
  ((gramMap G a x).restrictScalars ℝ).toContinuousLinearMap

private lemma invertible (a x : M) : (operator G a x).IsInvertible :=
  ⟨((solve G a x).restrictScalars ℝ).toContinuousLinearEquiv,rfl⟩

open ContinuousLinearMap in
private lemma opSmooth (a : M) {x : M} (ha : x ∈ E.patch a) :
    Sm (M:=M) (operator G a) x := by
  let col (i : Fin E.rank) : Vec E →L[ℝ] (Vec E →L[ℝ] Vec E) :=
    (restrictScalarsL K (Vec E) (Vec E) ℝ ℝ).comp
      (((smulRightL K (Vec E) (Vec E)) (proj i)).restrictScalars ℝ)
  have he : operator G a = fun y => ∑ i, col i (gramMap G a y (Pi.single i 1)) := by
    funext y
    apply ContinuousLinearMap.ext
    intro v
    rw [ContinuousLinearMap.sum_apply]
    change gramMap G a y v = ∑ i, v i • gramMap G a y (Pi.single i 1)
    simp only [← map_smul, ← map_sum]
    congr 1
    funext j
    simp [Finset.sum_apply, Pi.single_apply]
  rw [he]
  apply contMDiffAt_finsetSum (f:=fun i y => col i (gramMap G a y (Pi.single i 1)))
  intro i _
  have hc : ContDiff ℝ ∞ (fun v : Vec E => col i v) := by fun_prop
  exact hc.contMDiff.contMDiffAt.comp x
    (testsSmooth G a ha (fun y => emb G y (unitSection E a i y))
      (regular G (E.opened a) (unit_smooth E a i) ha))

private lemma backSmooth {U : Set M} (z : M → J G → K)
    (hz : ∀ x ∈ U, ∀ j, Sm (M:=M) (fun y => z y j) x) :
    E.SectionOn U (fun y => back G y (z y)) := by
  intro a i x hx
  have hi : Sm (M:=M) (fun y => (operator G a y).inverse) x :=
    (invertible G a x).contDiffAt_map_inverse.contMDiffAt.comp x (opSmooth G a hx.2)
  have he : (fun y => E.coord a y (back G y (z y))) =
      fun y => (operator G a y).inverse (tests G a y (z y)) := by
    funext y
    exact ((invertible G a y).inverse_apply_eq.mpr (coordinates G a y (z y)).symm).symm
  have h : Sm (M:=M) (fun y => E.coord a y (back G y (z y))) x := by
    rw [he]
    exact hi.clm_apply (testsSmooth G a hx.2 z (hz x hx.1))
  exact (contMDiffAt_pi_module_iff.mp h i).contMDiffWithinAt

private def dRead (s : Sec E) (x : M) : Tangent M x →ₗ[ℝ] (J G → K) :=
  LinearMap.pi fun j => (mfderiv M.model 𝓘(ℝ,K) (read G s j) x).toLinearMap

private lemma diffSmooth {U : Set M} (ho : IsOpen U) {s : Sec E} (hs : E.SectionOn U s)
    {X : ∀ x, Tangent M x} (hX : VectorFieldOn M U X) {x : M} (hx : x ∈ U) (j : J G) :
    Sm (M:=M) (fun y => dRead G s y (X y) j) x := by
  have ht := (regular G ho hs hx j).contMDiffAt_tangentMap
    (X:= (⟨x,X x⟩ : TangentBundle M.model M)) (m:=∞) (by simp)
  exact (contMDiff_snd_tangentBundle_modelSpace K 𝓘(ℝ,K)).contMDiffAt.comp x
    (ht.comp x (hX.contMDiffAt (ho.mem_nhds hx)))

private def deriv (s : Sec E) (x : M) :
    Tangent M x →ₗ[ℝ] RestrictScalars ℝ K (E.fiber x) where
  toFun v := back G x (dRead G s x v)
  map_add' v w := by rw [map_add, map_add]; rfl
  map_smul' r v := by
    rw [map_smul, ← IsScalarTower.algebraMap_smul K r (dRead G s x v), map_smul]
    rfl

private lemma readDiff {U : Set M} (ho : IsOpen U) {s : Sec E} (hs : E.SectionOn U s)
    {x : M} (hx : x ∈ U) (j : J G) :
    HasMFDerivAt M.model 𝓘(ℝ,K) (read G s j) x
      (mfderiv M.model 𝓘(ℝ,K) (read G s j) x) :=
  ((regular G ho hs hx j).mdifferentiableAt (by simp)).hasMFDerivAt

private def connection : E.Connection where
  D := deriv G
  smooth U ho s X hs hX := backSmooth G (fun y => dRead G s y (X y))
    (fun _ hx => diffSmooth G ho hs hX hx)
  locality := by
    intro U ho s t hs ht h x hx
    apply LinearMap.ext
    intro v
    change back G x (dRead G s x v) = back G x (dRead G t x v)
    congr 1
    funext j
    have he : read G s j =ᶠ[𝓝 x] read G t j := by
      filter_upwards [ho.mem_nhds hx] with y hy
      simp only [read,h y hy]
    exact DFunLike.congr_fun (he.mfderiv_eq (I:=M.model) (I':=𝓘(ℝ,K))) v
  add := by
    intro U ho s t hs ht x hx
    apply LinearMap.ext
    intro v
    change back G x (dRead G (fun y => s y + t y) x v) =
      back G x (dRead G s x v) + back G x (dRead G t x v)
    rw [← map_add]
    congr 1
    funext j
    have he : read G (fun y => s y + t y) j = read G s j + read G t j := by
      ext; simp [read]
    change mfderiv M.model 𝓘(ℝ,K) _ x v = _
    rw [he, ((readDiff G ho hs hx j).add (readDiff G ho ht hx j)).mfderiv]
    rfl
  leibniz := by
    intro U ho f s hf hs x hx v
    let c : K := mfderiv M.model 𝓘(ℝ,K) f x v
    have he : dRead G (fun y => f y • s y) x v =
        c • emb G x (s x) + f x • dRead G s x v := by
      funext j
      have hm : read G (fun y => f y • s y) j = f * read G s j := by
        ext; simp [read]
      have hd := ((hf.contMDiffAt (ho.mem_nhds hx)).mdifferentiableAt (by simp)).hasMFDerivAt
      change mfderiv M.model 𝓘(ℝ,K) (read G _ j) x v = _
      rw [hm, (hd.mul (readDiff G ho hs hx j)).mfderiv]
      change f x * dRead G s x v j + emb G x (s x) j * c =
        c * emb G x (s x) j + f x * dRead G s x v j
      ring
    change back G x (dRead G _ x v) = c • s x + f x • back G x (dRead G s x v)
    rw [he, map_add, map_smul, map_smul, retract]

private lemma compatible : MetricOnOpen (connection G) (metric G) := by
  intro U ho s u hs hu x hx v
  let C : K →L[ℝ] K := RCLike.conjCLE.toContinuousLinearMap
  let F (j : J G) := read G s j * (C ∘ read G u j)
  have hd (j : J G) := (readDiff G ho hs hx j).mul
    (C.hasMFDerivAt.comp x (readDiff G ho hu hx j))
  have H := HasMFDerivAt.sum (t:=Finset.univ) (f:=F) (fun j _ => hd j)
  have eq : (fun y => (metric G).h y (s y) (u y)) = ∑ j, F j := by
    funext y
    rw [Finset.sum_apply]
    rfl
  rw [eq, H.mfderiv]
  erw [ContinuousLinearMap.sum_apply (F := Tangent M x →L[ℝ] K) (α := Tangent M x) (β := K)]
  change _ = dot (emb G x (back G x (dRead G s x v))) (emb G x (u x)) +
    dot (emb G x (s x)) (emb G x (back G x (dRead G u x v)))
  rw [pairing, flipDot _ (emb G x (s x)), pairing, ← flipDot]
  unfold dot
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  change emb G x (s x) j * star (dRead G u x v j) +
    star (emb G x (u x) j) * dRead G s x v j = _
  ring

theorem compatible_exists {M : Manifold} {K : Type} [RCLike K] {E : SmoothBundle M K}
    (_hd : 0 < M.dim) (_hr : 0 < E.rank) (G : Background E) :
    ∃ (h : E.Metric) (D : E.Connection), MetricOnOpen D h :=
  ⟨metric G, connection G, compatible G⟩

end IndexGeometry.GEO12.Parabolic.Reference
