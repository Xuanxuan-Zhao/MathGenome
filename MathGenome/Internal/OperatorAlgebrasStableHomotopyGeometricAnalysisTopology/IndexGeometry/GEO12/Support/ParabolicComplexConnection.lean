import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.ParabolicMetricConnection
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.SobolevScaleRealization
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.ParabolicComplexConnection

noncomputable section
open scoped Manifold ContDiff ComplexConjugate
open Set
namespace IndexGeometry.GEO12.Parabolic.Reference
open Geometry Sobolev Sobolev.Scale Localization.Bundle
namespace Extension
variable {M : Manifold} {K : Type} [RCLike K] {E : SmoothBundle M K} {F : SmoothBundle M ℂ}

open Classical in
def imag (K : Type) [RCLike K] : ℂ →L[ℝ] K :=
  if (RCLike.I : K) = 0 then RCLike.ofRealCLM.comp Complex.imCLM else 0

local notation "P" => scalarProjection K
local notation "Q" => imag K
local notation "J" => scalarHom K

lemma complexCase (h : (RCLike.I : K) ≠ 0) (z : ℂ) : J (P z) = z := by
  have hi : J RCLike.I = Complex.I := by
    have hi := (RCLike.I_eq_zero_or_im_I_eq_one (K:=K)).resolve_left h
    apply Complex.ext <;> simp [scalarHom,complexify,hi]
  change J (projectScalar K z) = z
  rw [projectScalar,map_add,map_mul,scalar_real,scalar_real,hi,Complex.re_add_im]

lemma rebuild (z : ℂ) : J (P z) + Complex.I * J (Q z) = z := by
  by_cases h : (RCLike.I : K) = 0
  · change J (projectScalar K z) + _ = _
    simp [projectScalar,imag,h,scalar_real,mul_comm Complex.I,Complex.re_add_im]
  simp [imag,h,complexCase h]

lemma parts_mul (z w : ℂ) :
    P (z*w) = P z * P w + (-Q z) * Q w ∧
    Q (z*w) = Q z * P w + P z * Q w := by
  by_cases h : (RCLike.I : K) = 0
  · constructor <;> simp [scalarProjection,projectScalar,imag,h,Complex.mul_re,Complex.mul_im] <;> ring
  simp [imag,h]
  apply scalar_ext
  rw [map_mul (scalarHom K),complexCase h,complexCase h,complexCase h]

structure Frames (E : SmoothBundle M K) (F : SmoothBundle M ℂ) where
  patch : F.patch = E.patch
  σ : Fin E.rank ≃ Fin F.rank
  inc : Field E → Field F
  pr : Field F →+ Field E
  embed : ∀ u a x i, F.coord a x (inc u x) (σ i) = J (E.coord a x (u x) i)
  proj : ∀ w a x i, E.coord a x (pr w x) i = P (F.coord a x (w x) (σ i))

namespace Frames
variable (T : Frames E F)
def vec (x : M) : F.fiber x →ₗ[ℂ] (Fin E.rank → ℂ) where
  toFun w i := F.coord x x w (T.σ i)
  map_add' _ _ := by simp; rfl
  map_smul' _ _ := by simp; rfl

lemma inj (x : M) : Function.Injective (T.vec x) := by
  intro v w h
  apply (F.coord x x).injective
  funext j
  obtain ⟨i,rfl⟩ := T.σ.surjective j
  exact congrFun h i

def part (A : ℂ →L[ℝ] K) (x : M) : F.fiber x →+ E.fiber x where
  toFun w := (E.coord x x).symm fun i => A (T.vec x w i)
  map_zero' := by simp; rfl
  map_add' u v := by
    rw [← map_add,map_add]
    simp only [Pi.add_apply,map_add]
    rw [← map_add]; rfl

lemma readPart (A : ℂ →L[ℝ] K) (x : M) (w : F.fiber x) (i : Fin E.rank) :
    E.coord x x (T.part A x w) i = A (T.vec x w i) :=
  congrFun ((E.coord x x).apply_symm_apply _) i

def split (A : ℂ →L[ℝ] K) (w : Field F) : Field E := fun x => T.part A x (w x)

lemma projection (w : Field F) : T.split P w = T.pr w := by
  funext x
  apply (E.coord x x).injective
  funext i
  rw [T.proj,split,readPart]
  rfl

lemma smoothP {U : Set M} {s : Field F} (hs : F.SectionOn U s) :
    E.SectionOn U (T.split P s) := by
  rw [projection]
  intro a i
  simp only [T.proj,← T.patch]
  exact (scalarProjection K).contDiff.contMDiff.comp_contMDiffOn (hs a (T.σ i))

lemma smoothQ {U : Set M} {s : Field F} (hs : F.SectionOn U s) :
    E.SectionOn U (T.split Q s) := by
  by_cases h : (RCLike.I : K) = 0
  · have he : T.split Q s = T.split P (fun x => (-Complex.I) • s x) := by
      funext x
      apply (E.coord x x).injective
      funext i
      simp [split,readPart,imag,h,scalarProjection,projectScalar]
    rw [he]
    exact T.smoothP (section_smul contMDiffOn_const hs)
  intro a i
  simp [split,part,imag,h,← Pi.zero_def]
  change ScalarOn M _ (fun _ => (0 : K))
  exact contMDiffOn_const

def lift (x : M) (u : E.fiber x) : F.fiber x :=
  (F.coord x x).symm fun j => J (E.coord x x u (T.σ.symm j))

lemma vecLift (x : M) (u : E.fiber x) : T.vec x (T.lift x u) = cvec E x x u := by
  funext i
  simp [vec,lift,cvec]

lemma smoothLift {U : Set M} {s : Field E} (hs : E.SectionOn U s) :
    F.SectionOn U (fun x => T.lift x (s x)) := by
  have he : (fun x => T.lift x (s x)) = T.inc s := by
    funext x
    apply T.inj
    rw [vecLift]
    funext i
    exact (T.embed s x x i).symm
  rw [he]
  intro a j
  obtain ⟨i,rfl⟩ := T.σ.surjective j
  simp only [T.embed,T.patch]
  exact smoothComplexify.contMDiff.comp_contMDiffOn (hs a i)

def join (x : M) (u v : E.fiber x) := T.lift x u + Complex.I • T.lift x v

lemma vecJoin (x : M) (u v : E.fiber x) :
    T.vec x (T.join x u v) = cvec E x x u + Complex.I • cvec E x x v := by
  rw [join,map_add,map_smul,vecLift,vecLift]

lemma recover (x : M) (w : F.fiber x) :
    T.join x (T.part P x w) (T.part Q x w) = w := by
  apply T.inj
  rw [vecJoin]
  funext i
  simp only [cvec,Pi.add_apply,Pi.smul_apply,smul_eq_mul,readPart,rebuild]

lemma joinAdd (x : M) (u v p q : E.fiber x) :
    T.join x (u+p) (v+q) = T.join x u v + T.join x p q := by
  apply T.inj
  funext i
  simp only [map_add,vecJoin,cvec,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  ring

lemma joinMul (x : M) (z : ℂ) (u v : E.fiber x) :
    T.join x (P z • u + (-Q z) • v) (Q z • u + P z • v) = z • T.join x u v := by
  apply T.inj
  funext i
  simp only [map_smul,vecJoin,cvec,map_add,Pi.add_apply,Pi.smul_apply,smul_eq_mul,map_mul,map_neg]
  conv => rhs; lhs; rw [← rebuild (K:=K) z]
  linear_combination -J (Q z) * J (E.coord x x v i) * Complex.I_sq

lemma joinScale (x : M) (r : ℝ) (u v : E.fiber x) :
    T.join x ((r : K) • u) ((r : K) • v) = (r : ℂ) • T.join x u v := by
  apply T.inj
  funext i
  simp only [map_smul,vecJoin,cvec,Pi.add_apply,Pi.smul_apply,smul_eq_mul,map_mul,scalar_real]
  ring

variable (D : E.Connection)
def deriv (s : Field F) (x : M) :
    Tangent M x →ₗ[ℝ] RestrictScalars ℝ ℂ (F.fiber x) where
  toFun v := T.join x (covD D (T.split P s) x v) (covD D (T.split Q s) x v)
  map_add' v w := by
    unfold covD
    rw [map_add,map_add]
    exact T.joinAdd x _ _ _ _
  map_smul' r v := by
    unfold covD
    rw [map_smul,map_smul]
    exact T.joinScale x r _ _

lemma splitMul (f : M → ℂ) (s : Field F) :
    T.split P (fun y => f y • s y) =
      (fun y => P (f y) • T.split P s y + (-Q (f y)) • T.split Q s y) ∧
    T.split Q (fun y => f y • s y) =
      (fun y => Q (f y) • T.split P s y + P (f y) • T.split Q s y) := by
  constructor <;> funext x <;> apply (E.coord x x).injective <;> funext i <;>
    simp only [split,readPart,map_add,map_smul,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  · exact (parts_mul _ _).1
  · exact (parts_mul _ _).2

lemma product {U : Set M} (ho : IsOpen U) {f : M → ℂ} (hf : ScalarOn M U f)
    {s t : Field E} (hs : E.SectionOn U s) (ht : E.SectionOn U t)
    {x : M} (hx : x ∈ U) (v : Tangent M x) (A B : ℂ →L[ℝ] K) :
    covD D (fun y => A (f y) • s y + B (f y) • t y) x v =
      (A (mfderiv M.model 𝓘(ℝ,ℂ) f x v) • s x + B (mfderiv M.model 𝓘(ℝ,ℂ) f x v) • t x) +
      (A (f x) • covD D s x v + B (f x) • covD D t x v) := by
  have sm (C : ℂ →L[ℝ] K) : ScalarOn M U (C ∘ f) :=
    C.contDiff.contMDiff.comp_contMDiffOn hf
  have hd := ((hf.contMDiffAt (ho.mem_nhds hx)).mdifferentiableAt (by simp)).hasMFDerivAt
  unfold covD
  erw [D.add U ho _ _ (section_smul (sm A) hs) (section_smul (sm B) ht) x hx,
    LinearMap.add_apply,D.leibniz U ho _ _ (sm A) hs x hx,D.leibniz U ho _ _ (sm B) ht x hx,
    (A.hasMFDerivAt.comp x hd).mfderiv,(B.hasMFDerivAt.comp x hd).mfderiv]
  exact add_add_add_comm _ _ _ _

def conn : F.Connection where
  D := T.deriv D
  smooth U ho s X hs hX :=
    section_add (T.smoothLift (D.smooth U ho _ X (T.smoothP hs) hX))
      (section_smul (contMDiffOn_const (c:=Complex.I))
        (T.smoothLift (D.smooth U ho _ X (T.smoothQ hs) hX)))
  locality := by
    intro U ho s t hs ht h x hx
    have eq (A : ℂ →L[ℝ] K) (y) (hy : y ∈ U) :
        T.split A s y = T.split A t y := by rw [split,split,h y hy]
    apply LinearMap.ext
    intro v
    simp only [deriv,LinearMap.coe_mk,covD,
      D.locality U ho _ _ (T.smoothP hs) (T.smoothP ht) (eq P) x hx,
      D.locality U ho _ _ (T.smoothQ hs) (T.smoothQ ht) (eq Q) x hx]
  add := by
    intro U ho s t hs ht x hx
    have eq (A : ℂ →L[ℝ] K) :
        T.split A (fun y => s y + t y) = fun y => T.split A s y + T.split A t y := by
      funext y
      simp [split]
    apply LinearMap.ext
    intro v
    simp only [deriv,LinearMap.coe_mk,covD,eq,
      D.add U ho _ _ (T.smoothP hs) (T.smoothP ht) x hx,
      D.add U ho _ _ (T.smoothQ hs) (T.smoothQ ht) x hx,LinearMap.add_apply]
    exact T.joinAdd x _ _ _ _
  leibniz := by
    intro U ho f s hf hs x hx v
    change T.join x (covD D (T.split P _) x v) (covD D (T.split Q _) x v) =
      (@id ℂ (mfderiv M.model 𝓘(ℝ,ℂ) f x v)) • s x +
      f x • T.join x (covD D (T.split P s) x v) (covD D (T.split Q s) x v)
    have hp := product D ho hf (T.smoothP hs) (T.smoothQ hs) hx v
    rw [(T.splitMul f s).1,(T.splitMul f s).2]
    simp only [show ∀ z, -Q z = (-Q) z from fun _ => rfl]
    rw [hp P (-Q),hp Q P]
    erw [joinAdd,joinMul,joinMul]
    exact congrArg (fun w => (@id ℂ (mfderiv M.model 𝓘(ℝ,ℂ) f x v)) • w +
      f x • T.join x (covD D (T.split P s) x v) (covD D (T.split Q s) x v)) (T.recover x (s x))

open JointExpansions.AN19
variable (h : E.Metric)

def pair (x : M) (s t : F.fiber x) := fiberPair (gramAt h x x) (T.vec x s) (T.vec x t)

def rot (K : Type) [RCLike K] : K →L[ℝ] ℂ := Complex.I • complexifyCLM K

lemma pairJoin (x : M) (u v p q : E.fiber x) :
    T.pair h x (T.join x u v) (T.join x p q) =
      complexifyCLM K (h.h x u p) + rot K (h.h x v p) +
      (-rot K) (h.h x u q) + complexifyCLM K (h.h x v q) := by
  rw [pair,vecJoin,vecJoin,pair_expand,gram_eval,gram_eval,gram_eval,gram_eval,sub_eq_add_neg]
  rfl

lemma pairParts (s t : Field F) :
    (fun x => T.pair h x (s x) (t x)) =
      fun x => complexifyCLM K (h.h x (T.split P s x) (T.split P t x)) +
        rot K (h.h x (T.split Q s x) (T.split P t x)) +
        (-rot K) (h.h x (T.split P s x) (T.split Q t x)) +
        complexifyCLM K (h.h x (T.split Q s x) (T.split Q t x)) := by
  funext x
  rw [← pairJoin,split,split,split,split,recover,recover]

def metric : F.Metric where
  h := T.pair h
  add x u v w := by
    simp only [pair,fiberPair,map_add,Matrix.mulVec_add,Pi.add_apply,mul_add,Finset.sum_add_distrib]
  linear x a v w := by
    simp only [pair,fiberPair,map_smul,Matrix.mulVec_smul,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _
  hermitian x v w := by
    rw [← T.recover x v,← T.recover x w,pair,pair,vecJoin,vecJoin,pair_expand,pair_expand]
    simp only [gram_eval]
    change _ = conj _
    simp only [map_add,map_sub,map_mul,Complex.conj_I,← scalar_star,← h.hermitian]
    ring
  positive x v hv := gram_positive h x x _ (fun he => hv (T.inj x (he.trans (map_zero _).symm)))
  smooth U ho s t hs ht := by
    rw [pairParts]
    have sm (A : K →L[ℝ] ℂ) {u v : Field E} (hu : E.SectionOn U u) (hv : E.SectionOn U v) :
        ScalarOn M U (fun x => A (h.h x (u x) (v x))) :=
      A.contDiff.contMDiff.comp_contMDiffOn (h.smooth U ho u v hu hv)
    exact (((sm _ (T.smoothP hs) (T.smoothP ht)).add
      (sm _ (T.smoothQ hs) (T.smoothP ht))).add
      (sm _ (T.smoothP hs) (T.smoothQ ht))).add (sm _ (T.smoothQ hs) (T.smoothQ ht))

lemma compatible (hc : MetricOnOpen D h) : MetricOnOpen (T.conn D) (T.metric h) := by
  intro U ho s t hs ht x hx v
  let term (A : K →L[ℝ] ℂ) (u w : Field E) := fun y => A (h.h y (u y) (w y))
  have diff (A : K →L[ℝ] ℂ) {u w : Field E} (hu : E.SectionOn U u) (hw : E.SectionOn U w) :
      HasMFDerivAt M.model 𝓘(ℝ,ℂ) (term A u w) x
        (A.comp (mfderiv M.model 𝓘(ℝ,K) (fun y => h.h y (u y) (w y)) x)) :=
    A.hasMFDerivAt.comp x
      (((h.smooth U ho u w hu hw).contMDiffAt (ho.mem_nhds hx)).mdifferentiableAt
        (by simp)).hasMFDerivAt
  have a := T.smoothP hs
  have b := T.smoothQ hs
  have c := T.smoothP ht
  have d := T.smoothQ ht
  have hd := (((diff (complexifyCLM K) a c).add (diff (rot K) b c)).add
    (diff (-rot K) a d)).add (diff (complexifyCLM K) b d)
  change mfderiv M.model 𝓘(ℝ,ℂ) (fun y => T.pair h y (s y) (t y)) x v =
    T.pair h x (T.join x (covD D (T.split P s) x v) (covD D (T.split Q s) x v)) (t x) +
    T.pair h x (s x) (T.join x (covD D (T.split P t) x v) (covD D (T.split Q t) x v))
  rw [pairParts]
  erw [hd.mfderiv]
  have recov (u : Field F) : u x = T.join x (T.split P u x) (T.split Q u x) :=
    (T.recover x _).symm
  conv => rhs; rw [recov t,recov s,pairJoin,pairJoin]
  let delta (u w : Field E) : K :=
    mfderiv M.model 𝓘(ℝ,K) (fun y => h.h y (u y) (w y)) x v
  change complexifyCLM K (delta (T.split P s) (T.split P t)) +
      rot K (delta (T.split Q s) (T.split P t)) +
      (-rot K) (delta (T.split P s) (T.split Q t)) +
      complexifyCLM K (delta (T.split Q s) (T.split Q t)) = _
  have law {u w : Field E} (hu : E.SectionOn U u) (hw : E.SectionOn U w) :
      delta u w = h.h x (covD D u x v) (w x) + h.h x (u x) (covD D w x v) :=
    hc U ho u w hu hw x hx v
  rw [law a c,law b c,law a d,law b d]
  simp only [map_add]
  abel

lemma projDeriv (s : Field F) (x : M) (v : Tangent M x) :
    T.part P x (covD (T.conn D) s x v) = covD D (T.split P s) x v := by
  have hzero (hi : (RCLike.I : K) ≠ 0) : covD D (T.split Q s) x v = 0 := by
    have he : T.split Q s = 0 := by
      funext y
      apply (E.coord y y).injective
      funext i
      simp [split,readPart,imag,hi]
    rw [he]
    simpa using (cov_sum D isOpen_univ (mem_univ x) v (fun _ : Unit => (0 : Field E))
      (fun _ => by intro a i; simp only [Pi.zero_apply,map_zero]; exact contMDiffOn_const)
      ∅).2
  let u := covD D (T.split P s) x v
  let w := covD D (T.split Q s) x v
  change T.part P x (T.join x u w) = u
  apply (E.coord x x).injective
  funext i
  rw [readPart,vecJoin,Pi.add_apply,Pi.smul_apply,smul_eq_mul,map_add]
  have hp (z : K) : P (J z) = z := RCLike.re_add_im _
  unfold cvec
  rw [hp]
  by_cases hi : (RCLike.I : K) = 0
  · have hz (r : K) : RCLike.im r = 0 := by simpa [hi] using (RCLike.mul_im_I_ax r).symm
    simp [scalarProjection,projectScalar,hi,scalarHom,complexify,hz]
  rw [show w = 0 from hzero hi]
  simp

lemma projScale (x : M) (r : ℝ) (w : F.fiber x) :
    T.part P x ((r : ℂ) • w) = (r : K) • T.part P x w := by
  apply (E.coord x x).injective
  funext i
  simp only [map_smul,Pi.smul_apply,smul_eq_mul,readPart]
  rw [← scalar_real K r]
  exact project_mul _ _

lemma rough (g : RiemannianMetric M) (s : Field F) :
    T.pr (roughLaplacian g (T.conn D) s) = roughLaplacian g D (T.pr s) := by
  rw [← projection,← projection]
  funext x
  change T.part P x (roughLaplacian g (T.conn D) s x) = _
  have he (X : TangentField M) :
      T.split P (bundleNabla (T.conn D) X s) = bundleNabla D X (T.split P s) :=
    funext fun y => T.projDeriv D s y (X y)
  simp only [roughLaplacian,map_neg,map_sum]
  apply congrArg Neg.neg
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  erw [T.projScale x ((gram g x (basis x))⁻¹ i j),map_sub,projDeriv,projDeriv,he]

end Frames
end Extension

theorem complex_heat_exists : Specs.IndexGeometry.GEO12.Parabolic.complexHeatExistsType := by
  intro M K _ E hd hr G F patch σ inc pr embed proj
  let T : Extension.Frames E F := ⟨patch,σ,inc,pr,embed,proj⟩
  obtain ⟨h,D,hc⟩ := compatible_exists hd hr G
  let B : Heat.Data F := {
    closed := G.closed
    dim := hd
    g := G.metric
    h := T.metric h
    D := T.conn D
    metric := T.compatible D h hc
    V := fun _ => 0
    smooth := by
      intro U _ s _ a i
      simp only [LinearMap.zero_apply,map_zero,Pi.zero_apply]
      exact contMDiffOn_const
    symmetric := by
      intro x v w
      simp only [LinearMap.zero_apply,metric_zero]
      rw [(T.metric h).hermitian,metric_zero,star_zero] }
  refine ⟨D,B,rfl,fun w _ => ?_⟩
  have he : Heat.L B w = roughLaplacian G.metric (T.conn D) w := by
    funext x
    simp [Heat.L,B]
  rw [he]
  exact T.rough D G.metric w

end IndexGeometry.GEO12.Parabolic.Reference
