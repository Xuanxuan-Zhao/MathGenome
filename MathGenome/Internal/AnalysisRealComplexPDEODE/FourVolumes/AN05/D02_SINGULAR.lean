import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.D02_SINGULAR
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.C06_OKA
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.C01_IMPLICIT
import Mathlib.LinearAlgebra.Matrix.Rank

import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.D02_IDEAL
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.ReducedRank
noncomputable section
open Filter Topology Set
namespace FourVolumes.AN05

theorem singularRank_conditional : Expected.reducedRank → Expected.singularRank := id

namespace Singular
open Oka SpaceCharts
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency.types false
variable {n m k : ℕ} {Z U : Set (Cn n)} {x : Cn n}

/-- Local finite equations, with an arbitrary finite index. -/
def Cut (x : Cn n) (P : Cn n → Prop) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (f : ι → Cn n → ℂ),
    (∀ i, ∀ᶠ y in 𝓝 x, DifferentiableAt ℂ (f i) y) ∧
    ∀ᶠ y in 𝓝 x, P y ↔ ∀ i, f i y = 0

variable {P Q : Cn n → Prop}

lemma Cut.congr (h : Cut x P) (e : ∀ᶠ y in 𝓝 x, P y ↔ Q y) : Cut x Q := by
  obtain ⟨I,F,f,d,h⟩ := h
  exact ⟨I,F,f,d,(h.and e).mono fun _ a => a.2.symm.trans a.1⟩

lemma Cut.and (h : Cut x P) (l : Cut x Q) : Cut x (fun y => P y ∧ Q y) := by
  obtain ⟨I,F,f,d,h⟩ := h
  obtain ⟨J,G,g,b,l⟩ := l
  refine ⟨I ⊕ J,inferInstance,Sum.elim f g,fun i => Sum.recOn i d b,?_⟩
  filter_upwards [h,l] with y a c
  simp [a,c,Sum.forall]

lemma Cut.or (h : Cut x P) (l : Cut x Q) : Cut x (fun y => P y ∨ Q y) := by
  obtain ⟨I,F,f,d,h⟩ := h
  obtain ⟨J,G,g,b,l⟩ := l
  refine ⟨I × J,inferInstance,fun i z => f i.1 z * g i.2 z,
    fun i => ((d i.1).and (b i.2)).mono fun _ a => a.1.mul a.2,?_⟩
  filter_upwards [h,l] with y a c
  simp only [a,c,Prod.forall,mul_eq_zero]
  grind

lemma cutFalse (x : Cn n) : Cut x (fun _ => False) :=
  ⟨Unit,inferInstance,fun _ _ => 1,fun _ => Eventually.of_forall fun _ =>
    differentiableAt_const _,Eventually.of_forall fun _ => by simp⟩

lemma cutAny {ι : Type} [Fintype ι] (p : ι → Cn n → Prop)
    (h : ∀ i, Cut x (p i)) : Cut x (fun y => ∃ i, p i y) := by
  classical
  suffices ∀ s : Finset ι, Cut x (fun y => ∃ i ∈ s, p i y) by
    simpa using this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simpa using cutFalse x
  | @insert i s _ ih =>
    apply ((h i).or ih).congr
    exact Eventually.of_forall fun _ => by simp

lemma cutOf (a : IsAnalyticSubset U Z) (hx : x ∈ U) : Cut x (· ∈ Z) := by
  obtain ⟨V,o,b,_,r,f,d,e⟩ := a.2.2 x hx
  exact ⟨Fin r,inferInstance,f,fun i => (o.eventually_mem b).mono fun _ h =>
    (powerDifferentiable (d i)).differentiableAt (o.mem_nhds h),(o.eventually_mem b).mono e⟩

lemma analyticOf (o : IsOpen U) (s : Z ⊆ U) (h : ∀ x ∈ U, Cut x (· ∈ Z)) :
    IsAnalyticSubset U Z := by
  refine ⟨o,s,fun x hx => ?_⟩
  obtain ⟨I,F,f,d,e⟩ := h x hx
  obtain ⟨V,v,b,c⟩ := mem_nhds_iff.mp (((o.eventually_mem hx).and e).and (eventually_all.mpr d))
  let E := (Fintype.equivFin I).symm
  exact ⟨V,b,c,fun _ z => (v z).1.1,_,fun i => f (E i),fun i =>
    (holomorphicIff b).mpr fun _ z => ((v z).2 (E i)).differentiableWithinAt,
    fun _ z => (v z).1.2.trans E.forall_congr_right.symm⟩

abbrev Vanish (Z : Set (Cn n)) (x : Cn n) (g : germRing x) :=
  Germ.LiftRel (fun p c => p → c = 0) ((fun y => y ∈ Z) : Germ (𝓝 x) Prop) g.val

def Stalks (Z : Set (Cn n)) (g : Fin m → A n) :=
  ∀ᶠ y in 𝓝 (0 : Cn n), ∀ b : Rn n,
    Vanish Z y (translateGerm 0 y b) ↔ b ∈ Ideal.span (Set.range fun i => ev y (g i))

lemma represent (b : A n) :
    ∃ f : Cn n → ℂ, (∀ᶠ y in 𝓝 (0 : Cn n), DifferentiableAt ℂ f y) ∧
      ∀ᶠ y in 𝓝 (0 : Cn n), (translateGerm 0 y (ev y b)).val = (f : Germ (𝓝 y) ℂ) := by
  obtain ⟨f,⟨V,o,h,H⟩,e⟩ := (translateGerm 0 0 (ev 0 b)).property
  refine ⟨f,(o.eventually_mem h).mono fun _ z =>
    (powerDifferentiable H).differentiableAt (o.mem_nhds z),?_⟩
  simpa using recenter 0 b f e.symm

lemma realize {f : Cn n → ℂ} (d : ∀ᶠ y in 𝓝 (0 : Cn n), DifferentiableAt ℂ f y) :
    ∃ b : A n, ∀ᶠ y in 𝓝 (0 : Cn n),
      (translateGerm 0 y (ev y b)).val = (f : Germ (𝓝 y) ℂ) := by
  obtain ⟨V,v,o,h⟩ := mem_nhds_iff.mp d
  let a := ambientGerm f o ((holomorphicIff o).mpr fun _ z =>
    (v z).differentiableWithinAt) 0 h
  let b := Oka.lift (translateGerm 0 0 a)
  have H : (translateGerm 0 0 (ev 0 b)).val = (f : Germ (𝓝 (0 : Cn n)) ℂ) := by
    rw [show ev 0 b = translateGerm 0 0 a from ev_lift _,translate_cancel]
    rfl
  exact ⟨b,by simpa using recenter 0 b f H⟩

lemma stalks (gen : Expected.reducedGenerators) (a : IsAnalyticSubset U Z)
    (h : (0 : Cn n) ∈ U) : ∃ m, ∃ g : Fin m → A n, Stalks Z g := by
  let S : OriginGerm n := ⟨_,U,Z,h,a,rfl⟩
  obtain ⟨V,o,v,m,f,d,e⟩ := gen S Z rfl
  choose g hg using fun i => realize ((o.eventually_mem v).mono fun _ z =>
    (powerDifferentiable (d i)).differentiableAt (o.mem_nhds z))
  refine ⟨m,g,?_⟩
  unfold Stalks
  filter_upwards [o.eventually_mem v,eventually_all.mpr hg] with y hy he b
  have E : (fun i => ambientGerm (f i) o (d i) y hy) =
      translateGerm 0 y ∘ (fun i => ev y (g i)) :=
    funext fun i => Subtype.ext (he i).symm
  rw [Vanish,e y hy,E,Set.range_comp,← Ideal.map_span]
  constructor
  · intro hb
    have H := Ideal.mem_map_of_mem (translateGerm y 0) hb
    rw [Ideal.map_map,show (translateGerm y 0).comp (translateGerm 0 y) = RingHom.id _ from
      RingHom.ext (translate_cancel _ _),Ideal.map_id,translate_cancel] at H
    exact H
  exact Ideal.mem_map_of_mem _

lemma valueAt {g : germRing x} {f : Cn n → ℂ}
    (e : g.val = (f : Germ (𝓝 x) ℂ)) : germValue x g = f x := by
  obtain ⟨_,p,h,rfl⟩ := g
  exact (Germ.coe_eq.mp e).self_of_nhds

lemma vanAt {g : germRing x} (h : Vanish Z x g) (hx : x ∈ Z) : germValue x g = 0 := by
  obtain ⟨_,p,d,rfl⟩ := g
  exact (show ∀ᶠ y in 𝓝 x, y ∈ Z → p y = 0 from h).self_of_nhds hx


/-- The closure in Z of the nonzero set of a holomorphic function is
analytic. Relations modulo the reduced ideal generate its annihilator. -/
lemma cutSupport (aZ : Cut 0 (· ∈ Z)) {g : Fin m → A n} (hg : Stalks Z g) {f : Cn n → ℂ}
    (df : ∀ᶠ y in 𝓝 (0 : Cn n), DifferentiableAt ℂ f y) :
    Cut 0 (fun y => y ∈ Z ∧ ∃ᶠ z in 𝓝 y, z ∈ Z ∧ f z ≠ 0) := by
  obtain ⟨b,hb⟩ := realize df
  obtain ⟨r,B,H⟩ := quotientRows.{0} (fun _ : Fin 1 => b) g
  choose F D E using fun j => represent (B j 0)
  suffices Cut 0 (fun y => y ∈ Z ∧ ∀ i, F i y = 0) ∧
      (∀ᶠ y in 𝓝 (0 : Cn n), y ∈ Z → ((∃ᶠ z in 𝓝 y, z ∈ Z ∧ f z ≠ 0) ↔ ∀ i, F i y = 0)) by
    exact this.1.congr (this.2.mono fun _ h => and_congr_right fun t => (h t).symm)
  refine ⟨aZ.and ⟨Fin r,inferInstance,F,D,Eventually.of_forall fun _ => Iff.rfl⟩,?_⟩

  unfold Stalks at hg
  filter_upwards [hg,hb,H,eventually_all.mpr E,eventually_all.mpr D] with y k hy h e d yy
  let I := Ideal.span (Set.range fun i => ev y (g i))
  let p := Ideal.Quotient.mk I
  obtain ⟨rel,span⟩ := h p Ideal.Quotient.mk_surjective
    (fun _ => Ideal.Quotient.eq_zero_iff_mem)
  simp only [Fin.sum_univ_one] at rel span
  have zero (a : Rn n) : p a = 0 ↔ Vanish Z y (translateGerm 0 y a) :=
    Ideal.Quotient.eq_zero_iff_mem.trans (k a).symm
  constructor
  · intro fr j
    have T := (zero _).mp ((map_mul p _ _).trans (rel j))
    unfold Vanish at T
    rw [map_mul,Subring.coe_mul,e j,hy] at T
    have L : ∀ᶠ z in 𝓝 y, z ∈ Z → F j z * f z = 0 := T
    by_contra ne
    obtain ⟨z,⟨hz,nz⟩,t⟩ := ((fr.and_eventually
      ((d j).continuousAt.eventually_ne ne)).and_eventually L).exists
    exact (mul_ne_zero nz hz.2) (t hz.1)
  intro z
  have q : p (ev y b) ≠ 0 := by
    intro eq
    obtain ⟨c,hc⟩ := span (fun _ => 1) (by simp [eq])
    choose C hC using fun j => Ideal.Quotient.mk_surjective (c j)
    have T : p (1 - ∑ j, C j * ev y (B j 0)) = 0 := by
      rw [map_sub,map_one,map_sum]
      simp only [map_mul,p,hC]
      exact sub_eq_zero.mpr (hc 0)
    have V := (zero _).mp T
    · have w := vanAt V yy
      simp only [map_sub,map_one,map_sum,map_mul] at w
      have l (j) : germValue y (translateGerm 0 y (ev y (B j 0))) = 0 :=
        (valueAt (e j)).trans (z j)
      simp [l] at w

  have v := mt (zero _).mpr q
  unfold Vanish at v
  rw [hy] at v
  have fr : ∃ᶠ z in 𝓝 y, z ∈ Z ∧ f z ≠ 0 := by
    simpa using (show ¬ ∀ᶠ z in 𝓝 y, z ∈ Z → f z = 0 from v)
  exact fr

open Matrix Module

lemma pickRows (M : Matrix (Fin m) (Fin n) ℂ) (h : k ≤ M.rank) :
    ∃ a : Fin k → Fin m, (M.submatrix a id).rank = k := by
  classical
  obtain ⟨I,a,inj,sp,li⟩ := exists_linearIndependent' ℂ M.row
  let := Fintype.ofInjective a inj
  rw [Matrix.rank_eq_finrank_span_row,← sp,finrank_span_eq_card li] at h
  let e := (Fin.castLEEmb h).trans (Fintype.equivFin I).symm.toEmbedding
  have l : LinearIndependent ℂ (M.submatrix (a ∘ e) id).row := li.comp e e.injective
  exact ⟨_,l.rank_matrix.trans (Fintype.card_fin _)⟩

lemma minor (M : Matrix (Fin m) (Fin n) ℂ) :
    k ≤ M.rank ↔ ∃ a : Fin k → Fin m, ∃ b : Fin k → Fin n, (M.submatrix a b).det ≠ 0 := by
  constructor
  · intro h
    obtain ⟨a,ha⟩ := pickRows M h
    obtain ⟨b,hb⟩ := pickRows (M.submatrix a id)ᵀ (k := k) (by rw [rank_transpose,ha])
    refine ⟨a,b,?_⟩
    have e : (M.submatrix a b).rank = Fintype.card (Fin k) := by
      rw [← rank_transpose,Fintype.card_fin]
      exact hb
    exact (Matrix.isUnit_iff_isUnit_det _ |>.mp
      (mulVec_surjective_iff_isUnit.mp (mulVec_surjective_iff_rank_eq_card.mpr e))).ne_zero
  rintro ⟨a,b,h⟩
  have l := M.rank_submatrix_le a b
  rwa [rank_of_det_ne_zero h,Fintype.card_fin] at l

def jac (G : Cn n → Cn m) (y : Cn n) :=
  LinearMap.toMatrix' (fderiv ℂ G y).toLinearMap

lemma jacD {G : Cn n → Cn m} (d : DifferentiableOn ℂ G U) (o : IsOpen U)
    (hx : x ∈ U) (i : Fin m) (j : Fin n) :
    DifferentiableAt ℂ (fun y => jac G y i j) x := by
  let f := fun y => G y i
  have df := ((holomorphicMapIff o).mpr d).2 i
  obtain ⟨r,_,c,hs⟩ := df x hx
  have hn : polydisc x r ∈ 𝓝 x := by
    change ∀ᶠ y in 𝓝 x, ∀ j, ‖y j - x j‖ < r.val j
    exact eventually_all.mpr fun j =>
      (continuousAt_apply j x |>.sub (continuousAt_const (y := x j))).norm.eventually
        (gt_mem_nhds (by simpa using r.property j))
  apply ((powerDifferentiable ((Power.base hs).step j).holo).differentiableAt hn).congr_of_eventuallyEq
  filter_upwards [o.eventually_mem hx] with y hy
  have D := (d.differentiableAt (o.mem_nhds hy)).hasFDerivAt
  exact (Power.coord ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin m => ℂ) i).hasFDerivAt.comp y D) j).symm

lemma detD {G : Cn n → Cn m} (d : DifferentiableOn ℂ G U) (o : IsOpen U)
    (hx : x ∈ U) (a : Fin k → Fin m) (b : Fin k → Fin n) :
    DifferentiableAt ℂ (fun y => ((jac G y).submatrix a b).det) x := by
  simp only [Matrix.det_apply']
  exact DifferentiableAt.fun_sum fun σ _ => (differentiableAt_const _).mul
    (HasFDerivAt.finsetProd fun i _ => (jacD d o hx (a (σ i)) (b i)).hasFDerivAt).differentiableAt

lemma jacRank (G : Cn n → Cn m) (x : Cn n) :
    (jac G x).rank = finrank ℂ (LinearMap.range (fderiv ℂ G x).toLinearMap) := by
  rw [jac,Matrix.rank,← Matrix.toLin'_apply',Matrix.toLin'_toMatrix']


def Jump (Z : Set (Cn n)) (G : Cn n → Cn m) (y : Cn n) :=
  y ∈ Z ∧ ∃ᶠ z in 𝓝 y, z ∈ Z ∧ (jac G y).rank < (jac G z).rank

lemma cutJump (aZ : Cut 0 (· ∈ Z)) {g : Fin m → A n} (hg : Stalks Z g)
    {G : Cn n → Cn m} (d : DifferentiableOn ℂ G U) (o : IsOpen U) (h : (0 : Cn n) ∈ U) :
    Cut 0 (Jump Z G) := by
  classical
  let p := fun (k : Fin (n+1)) (y : Cn n) =>
    (jac G y).rank < k.val ∧ y ∈ Z ∧ ∃ᶠ z in 𝓝 y, z ∈ Z ∧ k.val ≤ (jac G z).rank
  have H (k : Fin (n+1)) : Cut 0 (p k) := by
    let I := (Fin k.val → Fin m) × (Fin k.val → Fin n)
    let f := fun (i : I) (z : Cn n) => ((jac G z).submatrix i.1 i.2).det
    have D (i : I) : ∀ᶠ z in 𝓝 (0 : Cn n), DifferentiableAt ℂ (f i) z :=
      (o.eventually_mem h).mono fun _ b => detD d o b _ _
    have L : Cut 0 (fun y => (jac G y).rank < k.val) := by
      refine ⟨I,inferInstance,f,D,Eventually.of_forall fun y => ?_⟩
      simp [← not_le,minor,I,f]
    apply L.and
    apply (cutAny _ (fun i => cutSupport aZ hg (D i))).congr
    refine Eventually.of_forall fun y => ?_
    simp only [I,f,Prod.exists,minor,← exists_and_left,frequently_exists]
  apply (cutAny p H).congr
  refine Eventually.of_forall fun y => ?_
  constructor
  · rintro ⟨k,l,z,fr⟩
    exact ⟨z,fr.mono fun _ a => ⟨a.1,l.trans_le a.2⟩⟩
  rintro ⟨z,fr⟩
  obtain ⟨w,_,e⟩ := fr.exists
  have a := e.trans_le (jac G w).rank_le_width
  exact ⟨⟨_,Nat.succ_lt_succ a⟩,Nat.lt_succ_self _,z,fr⟩

lemma lowRank {G : Cn n → Cn m} (d : DifferentiableOn ℂ G U) (o : IsOpen U)
    (h : x ∈ U) : ∀ᶠ y in 𝓝 x, (jac G x).rank ≤ (jac G y).rank := by
  obtain ⟨a,b,e⟩ := (minor (jac G x)).mp le_rfl
  filter_upwards [(detD d o h a b).continuousAt.eventually_ne e] with y t
  exact (minor _).mpr ⟨_,_,t⟩

lemma nonjump (Z : Set (Cn n)) (G : Cn n → Cn m) (h : x ∈ Z) :
    ∃ᶠ y in 𝓝 x, y ∈ Z ∧ ¬ Jump Z G y := by
  intro H
  obtain ⟨V,v,o,b⟩ := mem_nhds_iff.mp H
  let s := (fun y => (jac G y).rank) '' (V ∩ Z)
  have hs : s.Finite := (finite_Iic n).subset (by
    rintro _ ⟨y,_,rfl⟩
    exact (jac G y).rank_le_width)
  obtain ⟨_,⟨y,⟨l,r⟩,rfl⟩,maxi⟩ := hs.exists_maximal (show s.Nonempty from ⟨_,x,⟨b,h⟩,rfl⟩)
  apply v l
  refine ⟨r,fun j => j.2 ?_⟩
  filter_upwards [o.eventually_mem l] with z hz t
  exact not_le.mpr t.2 (maxi ⟨z,⟨hz,t.1⟩,rfl⟩ t.2.le)


def Tangents (Z : Set (Cn n)) (G : Cn n → Cn m) (x : Cn n) :=
  ∀ (p : Cn n → ℂ), (∀ᶠ z in 𝓝 x, DifferentiableAt ℂ p z) →
    (∀ᶠ z in 𝓝 x, z ∈ Z → p z = 0) →
    ∀ v, fderiv ℂ G x v = 0 → fderiv ℂ p x v = 0

lemma tangentsAt {g : Fin m → A n} {G : Cn n → Cn m}
    (k : ∀ b : Rn n, Vanish Z x (translateGerm 0 x b) ↔
      b ∈ Ideal.span (Set.range fun i => ev x (g i)))
    (E : ∀ i, (translateGerm 0 x (ev x (g i))).val =
      ((fun z => G z i) : Germ (𝓝 x) ℂ)) (d : DifferentiableAt ℂ G x) (h : x ∈ Z) :
    G x = 0 ∧ Tangents Z G x := by
  have z (i) : G x i = 0 := (valueAt (E i)).symm.trans
    (vanAt ((k _).mpr (Ideal.subset_span (mem_range_self i))) h)
  refine ⟨funext z,?_⟩
  intro p hp vp v hv
  obtain ⟨V,t,o,b⟩ := mem_nhds_iff.mp hp
  let a := ambientGerm p o ((holomorphicIff o).mpr fun _ l =>
    (t l).differentiableWithinAt) x b
  have ha := (k (translateGerm x 0 a)).mp (by rw [translate_cancel]; exact vp)
  obtain ⟨c,ec⟩ := Ideal.mem_span_range_iff_exists_fun.mp ha
  have rep (i) := (translateGerm 0 x (c i)).property
  choose f hf ef using rep
  have eq : (∑ i, f i * (fun z => G z i)) =ᶠ[𝓝 x] p := by
    have w := congrArg (translateGerm 0 x) ec
    rw [translate_cancel,map_sum] at w
    apply Germ.coe_eq.mp
    rw [Germ.coe_sum]
    change _ = a.val
    rw [← w]
    change _ = (germRing x).subtype (∑ i, translateGerm 0 x (c i * ev x (g i)))
    rw [map_sum]
    simp only [Subring.subtype_apply]
    simp only [map_mul,Subring.coe_mul,E,Germ.coe_mul,ef]
  have A (i) : DifferentiableAt ℂ (f i) x := by
    obtain ⟨W,e,l,u⟩ := hf i
    exact (powerDifferentiable u).differentiableAt (e.mem_nhds l)
  let P := fun i => (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin m => ℂ) i)
  have D (i) := (A i).hasFDerivAt.mul ((P i).hasFDerivAt.comp x d.hasFDerivAt)
  rw [← eq.fderiv_eq]
  erw [(HasFDerivAt.sum (u := Finset.univ) (fun i _ => D i)).fderiv]
  simp [P,hv,z]


lemma scalarStep {p : Cn n → ℂ} (d : ∀ᶠ y in 𝓝 x, DifferentiableAt ℂ p y)
    (j : Fin n) : ∀ᶠ y in 𝓝 x, DifferentiableAt ℂ (coordinateDeriv j p) y := by
  obtain ⟨V,t,o,b⟩ := mem_nhds_iff.mp d
  obtain ⟨r,_,c,hs⟩ := (holomorphicIff o).mpr
    (show DifferentiableOn ℂ p V from fun _ z => (t z).differentiableWithinAt) x b
  have hn : polydisc x r ∈ 𝓝 x := by
    change ∀ᶠ y in 𝓝 x, ∀ j, ‖y j - x j‖ < r.val j
    exact eventually_all.mpr fun j =>
      (continuousAt_apply j x |>.sub (continuousAt_const (y := x j))).norm.eventually
        (gt_mem_nhds (by simpa using r.property j))
  filter_upwards [eventually_eventually_nhds.mpr hn] with y hy
  exact (powerDifferentiable ((Power.base hs).step j).holo).differentiableAt hy

/-- A germ of a set with full tangent space along the set has no nonzero
holomorphic vanishing germs. Iterate differentiation and read Taylor coefficients. -/
lemma fullTangent {p : Cn n → ℂ} (hx : x ∈ Z)
    (H : ∀ f : Cn n → ℂ, (∀ᶠ y in 𝓝 x, DifferentiableAt ℂ f y) →
      (∀ᶠ y in 𝓝 x, y ∈ Z → f y = 0) →
      ∀ j, ∀ᶠ y in 𝓝 x, y ∈ Z → coordinateDeriv j f y = 0)
    (d : ∀ᶠ y in 𝓝 x, DifferentiableAt ℂ p y)
    (v : ∀ᶠ y in 𝓝 x, y ∈ Z → p y = 0) : ∀ᶠ y in 𝓝 x, p y = 0 := by
  let P := fun f : Cn n → ℂ => (∀ᶠ y in 𝓝 x, DifferentiableAt ℂ f y) ∧
      (∀ᶠ y in 𝓝 x, y ∈ Z → f y = 0)
  have L (β : MultiIndex n) : P (mixedDeriv β p) := by
    unfold mixedDeriv
    induction List.finRange n using List.reverseRecOn with
    | nil => exact ⟨d,v⟩
    | append_singleton l j ih =>
      simp only [List.foldl_append, List.foldl_cons, List.foldl_nil]
      generalize β j = k
      induction k with
      | zero => exact ih
      | succ k hk =>
        rw [Function.iterate_succ_apply']
        exact ⟨scalarStep hk.1 j,H _ hk.1 hk.2 j⟩
  obtain ⟨V,t,o,b⟩ := mem_nhds_iff.mp d
  obtain ⟨r,_,c,hs⟩ := (holomorphicIff o).mpr
    (show DifferentiableOn ℂ p V from fun _ z => (t z).differentiableWithinAt) x b
  have z (β) : c β = 0 := by
    have e := (L β).2.self_of_nhds hx
    rw [Power.center (Power.base hs)] at e
    exact (mul_eq_zero.mp e).resolve_left (by
      exact_mod_cast (Finset.prod_ne_zero_iff.mpr fun _ _ => Nat.factorial_ne_zero _ :
        multiFactorial β ≠ 0))
  have hn : polydisc x r ∈ 𝓝 x := by
    change ∀ᶠ y in 𝓝 x, ∀ j, ‖y j - x j‖ < r.val j
    exact eventually_all.mpr fun j =>
      (continuousAt_apply j x |>.sub (continuousAt_const (y := x j))).norm.eventually
        (gt_mem_nhds (by simpa using r.property j))
  filter_upwards [hn] with y hy
  simpa [z] using (hs.2 y hy).tsum_eq.symm


abbrev K (G : Cn n → Cn m) (x : Cn n) := LinearMap.ker (fderiv ℂ G x).toLinearMap

lemma count (G : Cn n → Cn m) (x : Cn n) :
    (jac G x).rank + finrank ℂ (K G x) = n := by
  rw [jacRank, K, LinearMap.finrank_range_add_finrank_ker,finrank_fin_fun]

lemma extendCoords (S : Submodule ℂ (Cn n)) :
    ∃ f : Cn n →L[ℂ] Cn (finrank ℂ S), ∀ v ∈ S, f v = 0 → v = 0 := by
  let E := LinearEquiv.ofFinrankEq (R := ℂ) S (Cn (finrank ℂ S)) (finrank_fin_fun ℂ).symm
  obtain ⟨F,hF⟩ := E.toLinearMap.exists_extend
  refine ⟨F.toContinuousLinearMap,fun v hv e => ?_⟩
  have w := DFunLike.congr_fun hF (⟨v,hv⟩ : S)
  exact congrArg Subtype.val (E.map_eq_zero_iff.mp (w.symm.trans e))

lemma localSlice {G : Cn n → Cn m} (d : DifferentiableOn ℂ G U) (o : IsOpen U)
    (h : x ∈ U) (z : x ∈ Z) (zero : ∀ᶠ y in 𝓝 x, y ∈ Z → G y = 0) :
    let k := finrank ℂ (K G x)
    ∃ (F : Cn n →L[ℂ] Cn k) (q : Cn k → Cn n),
      (∀ᶠ t in 𝓝 (F x), DifferentiableAt ℂ q t ∧ F (q t) = t) ∧
      ∀ᶠ y in 𝓝 x, y ∈ Z → q (F y) = y ∧
        ∀ v ∈ K G y, fderiv ℂ q (F y) (F v) = v := by
  intro k
  let D := (fderiv ℂ G x).toLinearMap
  let r := finrank ℂ (LinearMap.range D)
  obtain ⟨F,hF⟩ := extendCoords (K G x)
  obtain ⟨L,hL⟩ := extendCoords (LinearMap.range D)
  let E : (Cn k × Cn r) ≃L[ℂ] Cn n := ContinuousLinearEquiv.ofFinrankEq (by
    rw [finrank_prod,finrank_fin_fun,finrank_fin_fun,add_comm]
    exact D.finrank_range_add_finrank_ker)
  let T := fun y => E (F y,L (G y))
  let B := fun y => E.toContinuousLinearMap.comp (F.prod (L.comp (fderiv ℂ G y)))
  have DT (y) (hy : y ∈ U) : HasFDerivAt T (B y) y :=
    E.hasFDerivAt.comp y (F.hasFDerivAt.prodMk
      (L.hasFDerivAt.comp y (d.differentiableAt (o.mem_nhds hy)).hasFDerivAt))
  have inj : Function.Injective (B x) := by
    apply (injective_iff_map_eq_zero _).mpr
    intro v e
    have w : (F v,L (D v)) = (0,0) := E.injective (e.trans (map_zero E).symm)
    exact hF v (hL (D v) ⟨v,rfl⟩ (congrArg Prod.snd w)) (congrArg Prod.fst w)
  have bij : Function.Bijective (fderiv ℂ T x) := by
    rw [(DT x h).fderiv]
    exact ⟨inj,(LinearMap.injective_iff_surjective (f := (B x).toLinearMap)).mp inj⟩
  obtain ⟨V,W,H,b,s,w,hT,hH,maps,_,left,right⟩ := holomorphicInverse
    ((holomorphicMapIff o).mpr (show DifferentiableOn ℂ T U from
      fun y l => (DT y l).differentiableAt.differentiableWithinAt)) h bij
  let J : Cn k →L[ℂ] Cn n := E.toContinuousLinearMap.comp
    (ContinuousLinearMap.inl ℂ (Cn k) (Cn r))
  have e (y) (a : y ∈ Z → G y = 0) (l : y ∈ Z) : J (F y) = T y := by
    change E (F y,0) = E (F y,L (G y))
    rw [a l,map_zero]
  have dh (u) (hu : u ∈ W) := ((holomorphicMapIff hH.1).mp hH).differentiableAt
    (hH.1.mem_nhds hu)
  refine ⟨F,H ∘ J,?_,?_⟩
  · have j : J (F x) ∈ W := (e x zero.self_of_nhds z).symm ▸ w
    filter_upwards [J.continuous.continuousAt.eventually (hH.1.eventually_mem j)] with t ht
    exact ⟨(dh _ ht).comp t J.differentiableAt,
      congrArg Prod.fst (E.injective (show E (F (H (J t)),L (G (H (J t)))) = E (t,0) from right ht))⟩
  filter_upwards [zero,hT.1.eventually_mem b] with y a l hy
  have ey := e y a hy
  refine ⟨by rw [Function.comp_apply,ey,left l],fun v hv => ?_⟩
  have eq : H ∘ T =ᶠ[𝓝 y] id := (hT.1.eventually_mem l).mono fun _ u => left u
  have deriv := ((dh _ (maps l)).hasFDerivAt.comp y (DT y (s l))).unique
    ((hasFDerivAt_id (𝕜 := ℂ) y).congr_of_eventuallyEq eq)
  have j : J (F v) = B y v := by
    change E (F v,0) = E (F v,L (fderiv ℂ G y v))
    rw [show fderiv ℂ G y v = 0 from hv,map_zero]
  rw [((dh _ (show J (F y) ∈ W by rw [ey]; exact maps l)).hasFDerivAt.comp
    (F y) J.hasFDerivAt).fderiv,ContinuousLinearMap.comp_apply,ey,j]
  exact DFunLike.congr_fun deriv v

lemma regOfLocal {F : Cn n → Cn k} {q : Cn k → Cn n}
    (z : x ∈ Z)
    (l : ∀ᶠ y in 𝓝 x, DifferentiableAt ℂ F y ∧ (y ∈ Z → q (F y) = y))
    (r : ∀ᶠ t in 𝓝 (F x), DifferentiableAt ℂ q t ∧ q t ∈ Z ∧ F (q t) = t) :
    ReducedRegularAt Z x k := by
  obtain ⟨V,v,o,h⟩ := mem_nhds_iff.mp l
  have T : Tendsto q (𝓝 (F x)) (𝓝 x) := by
    simpa only [l.self_of_nhds.2 z] using r.self_of_nhds.1.continuousAt.tendsto
  obtain ⟨W,w,p,b⟩ := mem_nhds_iff.mp (r.and (T.eventually (o.eventually_mem h)))
  have d : DifferentiableOn ℂ F V := fun _ a => (v a).1.differentiableWithinAt
  have a := d.continuousOn.isOpen_inter_preimage o p
  refine ⟨z,V ∩ F ⁻¹' W,W,F,q,⟨h,b⟩,(holomorphicMapIff a).mpr (d.mono inter_subset_left),
    (holomorphicMapIff p).mpr (fun _ c => (w c).1.1.differentiableWithinAt),
    fun _ c => c.1.2,?_,fun _ c => (v c.1.1).2 c.2,fun _ c => (w c).1.2.2⟩
  exact fun _ c => ⟨⟨(w c).2,show F _ ∈ W by rw [(w c).1.2.2]; exact c⟩,(w c).1.2.1⟩

lemma regularOfMax (cz : Cut x (· ∈ Z)) {G : Cn n → Cn m}
    (d : DifferentiableOn ℂ G U) (o : IsOpen U) (h : x ∈ U) (z : x ∈ Z)
    (tg : ∀ᶠ y in 𝓝 x, y ∈ Z → G y = 0 ∧ Tangents Z G y)
    (maxi : ¬ Jump Z G x) : ∃ k, ReducedRegularAt Z x k := by
  let k := finrank ℂ (K G x)
  obtain ⟨F,q,r,l⟩ := localSlice d o h z (tg.mono fun _ a b => (a b).1)
  have e := (l.self_of_nhds z).1
  have tq : Tendsto q (𝓝 (F x)) (𝓝 x) := by
    simpa only [e] using r.self_of_nhds.1.continuousAt.tendsto
  have tf := F.continuous.tendsto x
  have eq : ∀ᶠ y in 𝓝 x, y ∈ Z → (jac G x).rank = (jac G y).rank := by
    have H : ¬ ∃ᶠ y in 𝓝 x, y ∈ Z ∧ (jac G x).rank < (jac G y).rank :=
      fun a => maxi ⟨z,a⟩
    filter_upwards [not_frequently.mp H,lowRank d o h] with y a b u
    exact le_antisymm b (le_of_not_gt fun w => a ⟨u,w⟩)
  have step (f : Cn k → ℂ) (df : ∀ᶠ t in 𝓝 (F x), DifferentiableAt ℂ f t)
      (vf : ∀ᶠ t in 𝓝 (F x), q t ∈ Z → f t = 0) (j : Fin k) :
      ∀ᶠ t in 𝓝 (F x), q t ∈ Z → coordinateDeriv j f t = 0 := by
    have dp : ∀ᶠ y in 𝓝 x, DifferentiableAt ℂ (f ∘ F) y :=
      (tf.eventually df).mono fun y a => a.comp y F.differentiableAt
    have vp : ∀ᶠ y in 𝓝 x, y ∈ Z → (f ∘ F) y = 0 := by
      filter_upwards [l,tf.eventually vf] with y a b u
      exact b (by rw [(a u).1]; exact u)
    filter_upwards [df,r,tq.eventually l,tq.eventually eq,tq.eventually tg,
      tq.eventually (eventually_eventually_nhds.mpr dp),
      tq.eventually (eventually_eventually_nhds.mpr vp)] with t dt rt lt et gt pt vt u
    let S := K G (q t)
    let M := F.toLinearMap.domRestrict S
    have inj : Function.Injective M := by
      intro v w a
      apply Subtype.ext
      rw [← (lt u).2 v v.property,← (lt u).2 w w.property,show F v = F w from a]
    have dim : finrank ℂ S = finrank ℂ (Cn k) := by
      rw [finrank_fin_fun]
      have a := count G x
      rw [et u] at a
      exact Nat.add_left_cancel ((count G (q t)).trans a.symm)
    obtain ⟨v,ev⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank dim).mp inj
      (Pi.single j 1)
    have A := (gt u).2 (f ∘ F) pt vt v v.property
    have b : DifferentiableAt ℂ f (F (q t)) := rt.2.symm ▸ dt
    rw [(b.hasFDerivAt.comp _ F.hasFDerivAt).fderiv,ContinuousLinearMap.comp_apply,
      rt.2,show F v = Pi.single j 1 from ev] at A
    rw [Power.coord dt.hasFDerivAt]
    exact A
  obtain ⟨I,i,f,b,c⟩ := cz
  have allzero (j : I) : ∀ᶠ t in 𝓝 (F x), (f j ∘ q) t = 0 :=
    fullTangent (Z := q ⁻¹' Z) (x := F x) (by show q (F x) ∈ Z; rwa [e]) step
      ((r.and (tq.eventually (b j))).mono fun t a => a.2.comp t a.1.1)
      ((tq.eventually c).mono fun _ a u => a.mp u j)
  refine ⟨k,regOfLocal (F := F) (q := q) z
    (l.mono fun _ a => ⟨F.differentiableAt,fun u => (a u).1⟩) ?_⟩
  filter_upwards [r,tq.eventually c,eventually_all.mpr allzero] with t a b w
  exact ⟨a.1,b.mpr w,a.2⟩

lemma kernelDim {G : Cn n → Cn m} (d : DifferentiableAt ℂ G x)
    (zero : ∀ᶠ y in 𝓝 x, y ∈ Z → G y = 0) (tg : Tangents Z G x)
    (reg : ReducedRegularAt Z x k) : finrank ℂ (K G x) = k := by
  obtain ⟨z,V,W,F,q,b,D,H,s,t,l,r⟩ := reg
  have a := s (show x ∈ V ∩ Z from ⟨b,z⟩)
  have e := l (show x ∈ V ∩ Z from ⟨b,z⟩)
  have df (y) (h : y ∈ V) := ((holomorphicMapIff D.1).mp D).differentiableAt (D.1.mem_nhds h)
  have dq (y) (h : y ∈ W) := ((holomorphicMapIff H.1).mp H).differentiableAt (H.1.mem_nhds h)
  have tq : Tendsto q (𝓝 (F x)) (𝓝 x) := by
    simpa only [e] using (dq _ a).continuousAt.tendsto
  let A := fderiv ℂ F x
  let B := fderiv ℂ q (F x)
  have L (v) (hv : v ∈ K G x) : B (A v) = v := by
    funext i
    let P := (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n => ℂ) i)
    let f := fun y => P (q (F y) - y)
    have p : ∀ᶠ y in 𝓝 x, DifferentiableAt ℂ f y := by
      filter_upwards [D.1.eventually_mem b,(df x b).continuousAt.eventually
        (H.1.eventually_mem a)] with y hy ht
      exact P.differentiableAt.comp y (((dq _ ht).comp y (df y hy)).sub differentiableAt_id)
    have w : ∀ᶠ y in 𝓝 x, y ∈ Z → f y = 0 := by
      filter_upwards [D.1.eventually_mem b] with y hy u
      simp only [f,l (show y ∈ V ∩ Z from ⟨hy,u⟩),sub_self,map_zero]
    have h := tg f p w v hv
    have J := P.hasFDerivAt.comp x (((dq _ a).hasFDerivAt.comp x
      (df x b).hasFDerivAt).sub (hasFDerivAt_id x))
    erw [J.fderiv] at h
    exact sub_eq_zero.mp h
  have R (v : Cn k) : A (B v) = v := by
    have E : F ∘ q =ᶠ[𝓝 (F x)] id := (H.1.eventually_mem a).mono fun _ h => r h
    have b' : q (F x) ∈ V := (t a).1
    have M := ((df _ b').hasFDerivAt.comp _ (dq _ a).hasFDerivAt).unique
      ((hasFDerivAt_id (𝕜 := ℂ) _).congr_of_eventuallyEq E)
    rw [e] at M
    exact DFunLike.congr_fun M v
  have sub (v : Cn k) : B v ∈ K G x := by
    have E : G ∘ q =ᶠ[𝓝 (F x)] fun _ => 0 := by
      filter_upwards [H.1.eventually_mem a,tq.eventually zero] with y u w
      exact w (t u).2
    have d' : DifferentiableAt ℂ G (q (F x)) := by rwa [e]
    have M := (d'.hasFDerivAt.comp _ (dq _ a).hasFDerivAt).unique
      ((hasFDerivAt_const (𝕜 := ℂ) (0 : Cn m) (F x)).congr_of_eventuallyEq E)
    rw [e] at M
    exact DFunLike.congr_fun M v
  let M := A.toLinearMap.domRestrict (K G x)
  have bij : Function.Bijective M :=
    ⟨fun v w a => Subtype.ext ((L _ v.property).symm.trans
      ((congrArg B a).trans (L _ w.property))),fun v => ⟨⟨B v,sub v⟩,R v⟩⟩
  exact (LinearEquiv.ofBijective M bij).finrank_eq.trans (finrank_fin_fun ℂ)

lemma noJumpOfReg {G : Cn n → Cn m} (d : DifferentiableOn ℂ G U) (o : IsOpen U)
    (h : x ∈ U) (tg : ∀ᶠ y in 𝓝 x, y ∈ Z → G y = 0 ∧ Tangents Z G y)
    (reg : ReducedRegularAt Z x k) : ¬ Jump Z G x := by
  have allK : ∀ᶠ y in 𝓝 x, ReducedRegularAt Z y k → finrank ℂ (K G y) = k := by
    filter_upwards [o.eventually_mem h,tg,eventually_eventually_nhds.mpr tg] with y u b c r
    exact kernelDim (d.differentiableAt (o.mem_nhds u)) (c.mono fun _ a l => (a l).1)
      (b r.1).2 r
  have a := count G x
  rw [allK.self_of_nhds reg] at a
  obtain ⟨_,V,W,F,q,b,D,H,s,t,l,r⟩ := reg
  intro j
  apply j.2
  filter_upwards [D.1.eventually_mem b,allK] with y u v w
  have c := count G y
  rw [v ⟨w.1,V,W,F,q,u,D,H,s,t,l,r⟩] at c
  exact w.2.ne (Nat.add_right_cancel (a.trans c.symm))

lemma centered (gen : Expected.reducedGenerators) (a : IsAnalyticSubset U Z)
    (h : (0 : Cn n) ∈ U) :
    Cut 0 (fun y => y ∈ Z ∧ ¬ ∃ k, ReducedRegularAt Z y k) ∧
    ((0 : Cn n) ∈ Z → ∃ᶠ y in 𝓝 (0 : Cn n), ∃ k, ReducedRegularAt Z y k) := by
  obtain ⟨m,g,hg⟩ := stalks gen a h
  choose f D E using fun i => represent (g i)
  let G := fun y i => f i y
  obtain ⟨V,v,o,b⟩ := mem_nhds_iff.mp (eventually_all.mpr D)
  have d : DifferentiableOn ℂ G V := fun y l =>
    (differentiableAt_pi.mpr (v l)).differentiableWithinAt
  have tg : ∀ᶠ y in 𝓝 (0 : Cn n), y ∈ Z → G y = 0 ∧ Tangents Z G y := by
    unfold Stalks at hg
    filter_upwards [hg,eventually_all.mpr E,o.eventually_mem b] with y k e hy
    exact tangentsAt k e (d.differentiableAt (o.mem_nhds hy))
  have L : ∀ᶠ y in 𝓝 (0 : Cn n), y ∈ Z → (¬ Jump Z G y ↔ ∃ k, ReducedRegularAt Z y k) := by
    filter_upwards [a.1.eventually_mem h,o.eventually_mem b,eventually_eventually_nhds.mpr tg]
      with y hy u t z
    exact ⟨regularOfMax (cutOf a hy) d o u z t,fun ⟨_,r⟩ => noJumpOfReg d o u t r⟩
  constructor
  · apply (cutJump (cutOf a h) hg d o b).congr
    filter_upwards [L] with y e
    exact ⟨fun j => ⟨j.1,fun u => (e j.1).mpr u j⟩,fun ⟨z,r⟩ =>
      by_contra fun w => r ((e z).mp w)⟩
  intro z
  exact ((nonjump Z G z).and_eventually L).mono fun _ w => (w.2 w.1.1).mp w.1.2

lemma cutPull (e : Cn n ≃ₜ Cn n) (d : Differentiable ℂ e)
    (h : Cut (e x) P) : Cut x (fun y => P (e y)) := by
  obtain ⟨I,F,f,b,c⟩ := h
  have t := e.continuous.tendsto x
  exact ⟨I,F,fun i => f i ∘ e,fun i =>
    (t.eventually (b i)).mono fun y a => a.comp y (d y), t.eventually c⟩

lemma regPull (e : Cn n ≃ₜ Cn n) (d : Differentiable ℂ e) (b : Differentiable ℂ e.symm)
    (h : ReducedRegularAt Z (e x) k) : ReducedRegularAt (e ⁻¹' Z) x k := by
  obtain ⟨z,V,W,F,q,l,D,H,s,t,L,R⟩ := h
  have o := D.1.preimage e.continuous
  refine ⟨z,e ⁻¹' V,W,F ∘ e,e.symm ∘ q,l,(holomorphicMapIff o).mpr
    (((holomorphicMapIff D.1).mp D).comp d.differentiableOn (mapsTo_preimage _ _)),
    (holomorphicMapIff H.1).mpr (b.comp_differentiableOn ((holomorphicMapIff H.1).mp H)),
    fun _ u => s ⟨u.1,u.2⟩,?_,?_,?_⟩
  · intro y hy
    change e (e.symm (q y)) ∈ V ∩ Z
    simpa using t hy
  · intro y hy
    exact (congrArg e.symm (L (show e y ∈ V ∩ Z from ⟨hy.1,hy.2⟩))).trans (e.symm_apply_apply y)
  · intro y hy
    simpa using R hy

lemma atPoint (gen : Expected.reducedGenerators) (a : IsAnalyticSubset U Z) (h : x ∈ U) :
    Cut x (fun y => y ∈ Z ∧ ¬ ∃ k, ReducedRegularAt Z y k) ∧
    (x ∈ Z → ∃ᶠ y in 𝓝 x, ∃ k, ReducedRegularAt Z y k) := by
  let e := Homeomorph.addRight x
  have ex : e 0 = x := zero_add _
  have z : e.symm x = 0 := e.symm_apply_eq.mpr ex.symm
  have d : Differentiable ℂ e := differentiable_id.add_const x
  have b : Differentiable ℂ e.symm := differentiable_id.sub_const x
  have B : IsAnalyticSubset (e ⁻¹' U) (e ⁻¹' Z) :=
    analyticOf (a.1.preimage e.continuous) (preimage_mono a.2.1)
      fun _ u => cutPull e d (cutOf a u)
  obtain ⟨c,r⟩ := centered gen B (show e 0 ∈ U by rwa [ex])
  have E (y) : (∃ k, ReducedRegularAt (e ⁻¹' Z) (e.symm y) k) ↔ ∃ k, ReducedRegularAt Z y k := by
    apply exists_congr
    intro k
    constructor
    · intro l
      simpa [show e.symm ⁻¹' (e ⁻¹' Z) = Z by ext; simp] using regPull e.symm b d (x := y) l
    intro l
    exact regPull e d b (by simpa)
  constructor
  · apply (cutPull e.symm b (x := x) (P := fun y =>
      y ∈ e ⁻¹' Z ∧ ¬ ∃ k, ReducedRegularAt (e ⁻¹' Z) y k) (by rwa [z])).congr
    exact Eventually.of_forall fun y => by simp only [E,mem_preimage,e.apply_symm_apply]
  intro hx u
  have T : Tendsto e (𝓝 0) (𝓝 x) := by simpa only [ex] using e.continuous.tendsto 0
  apply r (show e 0 ∈ Z by rwa [ex])
  filter_upwards [T.eventually u] with y hy l
  exact hy ((E (e y)).mp (by simpa))

end Singular
open Singular

theorem singularLocus_conditional : Expected.reducedGenerators → Expected.singularLocus := by
  intro gen n U Z a
  refine ⟨analyticOf a.1 (fun _ z => a.2.1 z.1) (fun _ h => (atPoint gen a h).1),?_⟩
  apply eq_empty_iff_forall_notMem.mpr
  intro x hx
  have H := mem_interior_iff_mem_nhds.mp hx
  rw [nhds_subtype,mem_comap] at H
  obtain ⟨V,v,s⟩ := H
  apply (atPoint gen a (a.2.1 x.property)).2 x.property
  filter_upwards [v] with y hy l
  obtain ⟨k,r⟩ := l
  exact s (show (⟨y,r.1⟩ : Z) ∈ Subtype.val ⁻¹' V from hy) ⟨k,r⟩

namespace Singular
open SpaceCharts TopologicalSpace TopCat.Presheaf
universe u
variable {X : TopCat.{u}} {A : ComplexSpace X} {n m k : ℕ}
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
variable (e : AnalyticChart A.toLocalComplexSheaf n)

lemma analyticChartRange : IsAnalyticSubset e.ambient (range e.coord) := by
  refine ⟨e.ambient.isOpen,?_,fun y hy => ⟨_,e.ambient.isOpen,hy,Subset.rfl,
    e.count,e.eqn,e.holo,fun z hz => ?_⟩⟩
  · rintro _ ⟨x,rfl⟩
    exact e.inside x
  rw [e.image]
  exact ⟨fun a => a.2,fun a => ⟨hz,a⟩⟩

lemma chartKernel (red : Expected.reducedQuotientIff) (h : SpaceReduced A)
    (x : e.domain) (g : germRing (e.coord x)) :
    e.proj x g = 0 ↔ Vanish (range e.coord) (e.coord x) g := by
  let a := e.coord x
  let L := Homeomorph.addRight a
  let Z := L ⁻¹' range e.coord
  let U := L ⁻¹' (e.ambient : Set (Cn n))
  have d : Differentiable ℂ L := differentiable_id.add_const a
  have B : IsAnalyticSubset U Z := analyticOf (e.ambient.isOpen.preimage L.continuous)
    (preimage_mono (analyticChartRange e).2.1)
    fun _ u => cutPull L d (cutOf (analyticChartRange e) u)
  have hz : (0 : Cn n) ∈ U := by
    show (0 : Cn n) + a ∈ e.ambient
    rw [zero_add]
    exact e.inside x
  let S : OriginGerm n := ⟨_,U,Z,hz,B,rfl⟩
  let F := fun i => translateGerm a 0
    (ambientGerm (e.eqn i) e.ambient.isOpen (e.holo i) a (e.inside x))
  let I := Ideal.span (range F)
  have eq (i) : (F i).val = ((fun z => e.eqn i (L z)) : Germ (𝓝 (0 : Cn n)) ℂ) := by
    change (fun z => e.eqn i (z - 0 + a) : Germ (𝓝 (0 : Cn n)) ℂ) = _
    simp only [sub_zero]
    rfl
  have seteq (z : Cn n) (h : z ∈ U) : z ∈ Z ↔ ∀ i, e.eqn i (L z) = 0 := by
    change L z ∈ range e.coord ↔ _
    rw [e.image]
    exact ⟨fun a => a.2,fun a => ⟨h,a⟩⟩
  have zero : IsZeroGermOf I S := by
    constructor
    · change I ≤ germVanishingIdeal S
      apply Ideal.span_le.mpr
      rintro _ ⟨i,rfl⟩
      change GermVanishes S (F i)
      unfold GermVanishes
      rw [eq]
      exact (B.1.eventually_mem hz).mono fun _ u b => (seteq _ u).mp b i
    intro T ht
    obtain ⟨V,Y,l,b,w⟩ := T.property
    have van (i) : ∀ᶠ z in 𝓝 (0 : Cn n), z ∈ Y → e.eqn i (L z) = 0 := by
      have t : GermVanishes T (F i) :=
        (show I ≤ germVanishingIdeal T from ht) (Ideal.subset_span (mem_range_self i))
      unfold GermVanishes at t
      rw [← w,eq] at t
      exact t
    change T.val ≤ ((fun z => z ∈ Z) : Germ (𝓝 (0 : Cn n)) Prop)
    rw [← w,Germ.coe_le]
    filter_upwards [B.1.eventually_mem hz,eventually_all.mpr van] with y u r t
    exact (seteq y u).mpr fun i => r i t
  obtain ⟨E,hE⟩ := (chartAlgebra e x).1
  let := h x.val
  have J : I = germVanishingIdeal S := (red I S zero).mp (isReduced_of_injective E E.injective)
  have m : e.proj x g = E (Ideal.Quotient.mk I (translateGerm a 0 g)) := by
    rw [hE]
    change _ = e.proj x (translateGerm 0 a (translateGerm a 0 g))
    rw [translate_cancel]
  rw [m,map_eq_zero_iff _ E.injective,Ideal.Quotient.eq_zero_iff_mem,J]
  obtain ⟨_,p,t,rfl⟩ := g
  change (∀ᶠ z in 𝓝 (0 : Cn n), L z ∈ range e.coord → p (z-0+a) = 0) ↔
    ∀ᶠ z in 𝓝 a, z ∈ range e.coord → p z = 0
  simp only [sub_zero]
  have l : map L (𝓝 0) = 𝓝 a := by rw [L.map_nhds_eq,show L 0 = a from zero_add _]
  exact (eventually_map (m := L) (P := fun y => y ∈ range e.coord → p y = 0)).symm.trans
    (by rw [l])


def pullAt {F : Cn n → Cn k} {U : Set (Cn n)} {x : Cn n}
    (h : HolomorphicMapOn F U) (hx : x ∈ U) : germRing (F x) →+* germRing x :=
  let D := (holomorphicMapIff h.1).mp h
  let t := (D.continuousOn.continuousAt (h.1.mem_nhds hx)).tendsto
  { toFun := fun g => ⟨g.val.compTendsto F t,by
      obtain ⟨f,⟨V,o,l,d⟩,a⟩ := g.property
      rw [← a]
      have b := D.continuousOn.isOpen_inter_preimage h.1 o
      exact ⟨f ∘ F,⟨_,b,⟨hx,l⟩,(holomorphicIff b).mpr
        ((powerDifferentiable d).comp (D.mono inter_subset_left) fun _ u => u.2)⟩,rfl⟩⟩
    map_zero' := Subtype.ext rfl
    map_one' := Subtype.ext rfl
    map_add' := by
      rintro ⟨_,f,_,rfl⟩ ⟨_,g,_,rfl⟩
      exact Subtype.ext rfl
    map_mul' := by
      rintro ⟨_,f,_,rfl⟩ ⟨_,g,_,rfl⟩
      exact Subtype.ext rfl }

lemma restrictOpen (V : Set (Cn n)) (o : IsOpen V) :
    ∃ (W : Opens X) (i : W ≤ e.domain),
      (∀ y : W, e.coord ⟨y.val,i y.property⟩ ∈ V) ∧
      ∀ y : e.domain, e.coord y ∈ V → y.val ∈ W := by
  let W := Subtype.val '' (e.coord ⁻¹' V)
  have p : IsOpen W := e.domain.isOpen.isOpenMap_subtype_val _
    (o.preimage e.embedding.continuous)
  have i : (⟨W,p⟩ : Opens X) ≤ e.domain := by
    rintro _ ⟨y,_,rfl⟩
    exact y.property
  refine ⟨⟨W,p⟩,i,?_,fun y h => ⟨y,h,rfl⟩⟩
  rintro ⟨_,y,h,rfl⟩
  exact h

lemma makeRegular (red : Expected.reducedQuotientIff) (h : SpaceReduced A)
    (x : e.domain) (reg : ReducedRegularAt (range e.coord) (e.coord x) k) :
    RegularPoint A x.val := by
  obtain ⟨_,U,V,F,q,b,D,H,s,t,L,R⟩ := reg
  obtain ⟨W,i,l,r⟩ := restrictOpen e U D.1
  let j : W → e.domain := fun y => ⟨y.val,i y.property⟩
  let c : W → Cn k := fun y => F (e.coord (j y))
  have M (y : W) : e.coord (j y) ∈ U ∩ range e.coord := ⟨l y,mem_range_self _⟩
  have inside (y) : c y ∈ V := s (M y)
  have eq (y) : q (c y) = e.coord (j y) := L (M y)
  have onto (z) (hz : z ∈ V) : z ∈ range c := by
    obtain ⟨a,y,u⟩ := t hz
    exact ⟨⟨y.val,r y (u.symm ▸ a)⟩,(congrArg F u).trans (R hz)⟩
  have dj : IsEmbedding j := IsEmbedding.of_comp (by unfold j; fun_prop)
    continuous_subtype_val IsEmbedding.subtypeVal
  have d := (holomorphicMapIff D.1).mp D
  have dq := (holomorphicMapIff H.1).mp H
  have emb : IsEmbedding c := by
    let C : W → V := fun y => ⟨c y,inside y⟩
    have cont : Continuous c := d.continuousOn.comp_continuous
      (e.embedding.continuous.comp dj.continuous) l
    have ec : IsEmbedding C := IsEmbedding.of_comp (cont.subtype_mk _)
      dq.continuousOn.domRestrict (show IsEmbedding ((V.domRestrict q) ∘ C) by
        rw [show V.domRestrict q ∘ C = e.coord ∘ j from funext eq]
        exact e.embedding.comp dj)
    exact IsEmbedding.subtypeVal.comp ec
  let P (y : W) := (e.proj (j y)).comp (pullAt D (l y))
  have ker (y : W) (g : germRing (c y)) : P y g = 0 ↔ g = 0 := by
    refine ⟨?_,fun a => a ▸ map_zero _⟩
    obtain ⟨_,f,_,rfl⟩ := g
    intro hg
    have w := (chartKernel e red h (j y) _).mp hg
    have v : ∀ᶠ z in 𝓝 (e.coord (j y)), z ∈ range e.coord → f (F z) = 0 := w
    have tq := (dq.continuousOn.continuousAt (H.1.mem_nhds (inside y))).tendsto
    rw [eq] at tq
    apply Subtype.ext
    change (f : Germ (𝓝 (c y)) ℂ) = ((fun _ : Cn k => (0 : ℂ)) : Germ (𝓝 (c y)) ℂ)
    apply Germ.coe_eq.mpr
    filter_upwards [tq.eventually v,H.1.eventually_mem (inside y)] with z a u
    exact (congrArg f (R u)).symm.trans (a (t u).2)
  have surj (y : W) : Function.Surjective (P y) := by
    intro a
    obtain ⟨⟨_,f,⟨B,o,u,p⟩,rfl⟩,rfl⟩ := e.onto (j y) a
    have ov := dq.continuousOn.isOpen_inter_preimage H.1 o
    have m : c y ∈ V ∩ q ⁻¹' B := ⟨inside y,show q (c y) ∈ B by rwa [eq]⟩
    let g := ambientGerm (f ∘ q) ov ((holomorphicIff ov).mpr
      ((powerDifferentiable p).comp (dq.mono inter_subset_left) fun _ v => v.2)) _ m
    refine ⟨g,sub_eq_zero.mp ?_⟩
    rw [show P y g = e.proj (j y) (pullAt D (l y) g) from rfl,← map_sub,chartKernel e red h]
    change ∀ᶠ z in 𝓝 (e.coord (j y)), z ∈ range e.coord → f (q (F z)) - f z = 0
    filter_upwards [D.1.eventually_mem (l y)] with z u w
    exact sub_eq_zero.mpr (congrArg f (L ⟨u,w⟩))
  refine ⟨k,⟨W,c,emb,⟨V,H.1⟩,0,Fin.elim0,fun a => Fin.elim0 a,?_,inside,P,surj,?_,?_,?_⟩,
    r x b,rfl⟩
  · ext z
    exact ⟨by rintro ⟨y,rfl⟩; exact ⟨inside y,fun a => Fin.elim0 a⟩,fun a => onto z a.1⟩
  · intro y g
    simpa using ker y g
  · intro y a g hg
    have E := e.constants (j y) a (pullAt D (l y) g) (by
      obtain ⟨_,p,_,rfl⟩ := g
      exact Germ.coe_eq.mpr ((Germ.coe_eq.mp hg).comp_tendsto
        (d.continuousOn.continuousAt (D.1.mem_nhds (l y))).tendsto))
    exact E.trans (by
      rw [← germ_res_apply A.ring.obj (CategoryTheory.homOfLE i) y.val y.property, A.natural])
  intro B f df y hy
  have ov := d.continuousOn.isOpen_inter_preimage D.1 B.isOpen
  obtain ⟨T,u,p,w,t'⟩ := e.sections ⟨_,ov⟩ (f ∘ F)
    ((holomorphicIff ov).mpr ((powerDifferentiable df).comp (d.mono inter_subset_left)
      fun _ v => v.2)) (j y) ⟨l y,hy⟩
  refine ⟨T ⊓ W,inf_le_right,A.ring.obj.map (Opens.infLELeft T W).op p,⟨w,y.property⟩,?_⟩
  intro z
  obtain ⟨hz,ez⟩ := t' ⟨z.val,z.property.1⟩
  refine ⟨hz.2,?_⟩
  rw [germ_res_apply]
  exact ez

lemma scalarSame (U V : Opens X) (x : X) (hx : x ∈ U) (hy : x ∈ V) (c : ℂ) :
    germ A.ring.obj U x hx (A.scalar U c) = germ A.ring.obj V x hy (A.scalar V c) := by
  rw [← germ_res_apply A.ring.obj (Opens.infLELeft U V) x ⟨hx,hy⟩,
    ← germ_res_apply A.ring.obj (Opens.infLERight U V) x ⟨hx,hy⟩,
    A.natural,A.natural]

variable (b : AnalyticChart A.toLocalComplexSheaf m)

lemma valueSame (y : X) (u : y ∈ e.domain) (v : y ∈ b.domain)
    (f : germRing (e.coord ⟨y,u⟩)) (g : germRing (b.coord ⟨y,v⟩))
    (a : e.proj ⟨y,u⟩ f = b.proj ⟨y,v⟩ g) :
    germValue _ f = germValue _ g := by
  obtain ⟨p,_,P,C,N,_⟩ := (chartAlgebra e ⟨y,u⟩).2
  obtain ⟨q,_,Q,D,M,_⟩ := (chartAlgebra b ⟨y,v⟩).2
  let c := germValue _ g
  have z : q (b.proj ⟨y,v⟩ g - germ A.ring.obj b.domain y v (A.scalar b.domain c)) = 0 := by
    rw [map_sub,Q,D,sub_self]
  have l := (N _).mpr ((M _).mp z)
  rw [map_sub,← a,P,scalarSame (A := A) b.domain e.domain y v u,C] at l
  exact sub_eq_zero.mp l

lemma changeCoord (x : e.domain) (hx : x.val ∈ b.domain) :
    ∃ F : Cn n → Cn m, (∀ᶠ z in 𝓝 (e.coord x), DifferentiableAt ℂ F z) ∧
      ∀ᶠ y in 𝓝 x, ∃ u : y.val ∈ b.domain, F (e.coord y) = b.coord ⟨y.val,u⟩ := by
  have one (j : Fin m) :
      ∃ f : Cn n → ℂ, (∀ᶠ z in 𝓝 (e.coord x), DifferentiableAt ℂ f z) ∧
        ∀ᶠ y in 𝓝 x, ∀ u : y.val ∈ b.domain, f (e.coord y) = b.coord ⟨y.val,u⟩ j := by
    obtain ⟨W,i,s,w,T⟩ := b.sections ⊤ (fun z => z j)
      ((holomorphicIff isOpen_univ).mpr (differentiable_apply j).differentiableOn)
      ⟨x.val,hx⟩ (mem_univ _)
    obtain ⟨V,f,d,L,l,r,p,t⟩ := sectionExtension e x W w s
    obtain ⟨a,_⟩ := t ⟨x.val,p⟩
    refine ⟨f,(V.isOpen.eventually_mem a).mono fun _ u =>
      (powerDifferentiable d).differentiableAt (V.isOpen.mem_nhds u),?_⟩
    filter_upwards [continuous_subtype_val.continuousAt.eventually (L.isOpen.eventually_mem p)]
      with y hy u
    obtain ⟨_,k⟩ := t ⟨y.val,hy⟩
    obtain ⟨_,g⟩ := T ⟨y.val,r hy⟩
    exact valueSame e b y.val y.property u _ _ (k.symm.trans g)
  choose f d t using one
  refine ⟨fun z j => f j z,(eventually_all.mpr d).mono fun _ h => differentiableAt_pi.mpr h,?_⟩
  filter_upwards [eventually_all.mpr t,continuous_subtype_val.continuousAt.eventually
    (b.domain.isOpen.eventually_mem hx)] with y a u
  exact ⟨u,funext fun j => a j u⟩

lemma regChart (x : e.domain) (hx : x.val ∈ b.domain) (hb : b.count = 0) :
    ReducedRegularAt (range e.coord) (e.coord x) m := by
  let y : b.domain := ⟨x.val,hx⟩
  obtain ⟨F,D,L⟩ := changeCoord e b x hx
  obtain ⟨q,H,R⟩ := changeCoord b e y x.property
  have f : F (e.coord x) = b.coord y := L.self_of_nhds.choose_spec
  have r : q (b.coord y) = e.coord x := R.self_of_nhds.choose_spec
  have P : ∀ᶠ z in 𝓝 (e.coord x), ∀ v : e.domain, e.coord v = z →
      ∃ u : v.val ∈ b.domain, F (e.coord v) = b.coord ⟨v.val,u⟩ := by
    rw [e.embedding.toIsInducing.nhds_eq_comap, eventually_comap] at L
    exact L
  have Q : ∀ᶠ z in 𝓝 (b.coord y), ∀ v : b.domain, b.coord v = z →
      ∃ u : v.val ∈ e.domain, q (b.coord v) = e.coord ⟨v.val,u⟩ := by
    rw [b.embedding.toIsInducing.nhds_eq_comap, eventually_comap] at R
    exact R
  have tf := D.self_of_nhds.continuousAt.tendsto
  have tq := H.self_of_nhds.continuousAt.tendsto
  rw [f] at tf
  rw [r] at tq
  apply regOfLocal (F := F) (q := q) (mem_range_self _)
  · filter_upwards [D,P,tf.eventually Q] with z d p t
    refine ⟨d,?_⟩
    rintro ⟨v,rfl⟩
    obtain ⟨u,a⟩ := p v rfl
    exact (congrArg q a).trans (t ⟨v.val,u⟩ a.symm).choose_spec
  rw [f]
  filter_upwards [H,Q,tq.eventually P,b.ambient.isOpen.eventually_mem (b.inside y)] with z d p t c
  have zmem : z ∈ range b.coord := by
    rw [b.image]
    exact ⟨c,fun i => (Nat.not_lt_zero i.val (hb ▸ i.isLt)).elim⟩
  obtain ⟨v,rfl⟩ := zmem
  obtain ⟨u,a⟩ := p v rfl
  exact ⟨d,⟨⟨v.val,u⟩,a.symm⟩,(congrArg F a).trans (t ⟨v.val,u⟩ a.symm).choose_spec⟩

lemma regIff (red : Expected.reducedQuotientIff) (h : SpaceReduced A)
    (x : e.domain) :
    RegularPoint A x.val ↔ ∃ k, ReducedRegularAt (range e.coord) (e.coord x) k := by
  constructor
  · rintro ⟨k,b,u,p⟩
    exact ⟨k,regChart e b x u p⟩
  rintro ⟨_,r⟩
  exact makeRegular e red h x r

lemma chartEquations (x : e.domain) {Z : Set X} {T : Set (Cn n)}
    (a : IsAnalyticSubset e.ambient T)
    (l : ∀ y : e.domain, y.val ∈ Z ↔ e.coord y ∈ T) :
    ∃ U : Opens X, x.val ∈ U ∧ ∃ (k : ℕ) (s : Fin k → Scalars A.ring U),
      ∀ y : U, y.val ∈ Z ↔ ∀ i, VanishesAt A (s i) y := by
  obtain ⟨V,o,h,_,k,f,d,w⟩ := a.2.2 _ (e.inside x)
  choose W i s u v using fun j => e.sections ⟨V,o⟩ (f j) (d j) x h
  obtain ⟨L,r,b,c⟩ := restrictOpen e V o
  have ne : ∀ᶠ y in 𝓝 x.val, y ∈ L ∧ ∀ j, y ∈ W j :=
    (L.isOpen.eventually_mem (c x h)).and
      (eventually_all.mpr fun j => (W j).isOpen.eventually_mem (u j))
  obtain ⟨D,p,t,m⟩ := mem_nhds_iff.mp ne
  let U : Opens X := ⟨D,t⟩
  have incl (j) : U ≤ W j := fun _ a => (p a).2 j
  refine ⟨U,m,k,fun j => A.ring.obj.map (CategoryTheory.homOfLE (incl j)).op (s j),fun y => ?_⟩
  let z : e.domain := ⟨y.val,r (p y.property).1⟩
  refine (l z).trans ((w _ (b ⟨y.val,(p y.property).1⟩)).trans (forall_congr' fun j => ?_))
  obtain ⟨q,_,Q,_,M,_⟩ := (chartAlgebra e z).2
  obtain ⟨_,eq⟩ := v j ⟨y.val,incl j y.property⟩
  unfold VanishesAt
  rw [germ_res_apply,eq,← M,Q]
  rfl

end Singular

universe u
theorem spaceSingularLocus_conditional :
    Expected.reducedGenerators → Expected.reducedQuotientIff → Expected.spaceSingularLocus.{u} := by
  intro gen red X A h
  have result : Expected.singularLocus := singularLocus_conditional gen
  refine ⟨?_,?_,fun e x => regIff e red h x⟩
  · intro x
    obtain ⟨n,e,hx⟩ := A.cover x
    apply chartEquations e ⟨x,hx⟩ (result (analyticChartRange e)).1
    intro y
    exact ⟨fun a => ⟨mem_range_self _,mt (regIff e red h y).mpr a⟩,
      fun a => mt (regIff e red h y).mp a.2⟩
  apply eq_empty_iff_forall_notMem.mpr
  intro x hx
  obtain ⟨n,e,u⟩ := A.cover x
  let E := e.embedding.toHomeomorph
  let y : e.domain := ⟨x,u⟩
  have s := (result (analyticChartRange e)).2
  have v : E y ∈ interior {z : range e.coord | ¬ ∃ k, ReducedRegularAt (range e.coord) z.val k} := by
    rw [mem_interior_iff_mem_nhds]
    have t : Tendsto (Subtype.val ∘ E.symm) (𝓝 (E y)) (𝓝 x) := by
      simpa only [Function.comp_apply,E.symm_apply_apply,y] using
        (continuous_subtype_val.comp E.symm.continuous).tendsto (E y)
    filter_upwards [t (mem_interior_iff_mem_nhds.mp hx)] with z hz
    have a := mt (regIff e red h (E.symm z)).mpr hz
    rwa [show e.coord (E.symm z) = z.val from congrArg Subtype.val (E.apply_symm_apply z)] at a
  rw [s] at v
  exact v

end FourVolumes.AN05

universe v8_closure_309c711e33d8075f_u0
theorem _root_.«FourVolumes».«AN05».«singularLocus» : _root_.«FourVolumes».«AN05».«Expected».«singularLocus» :=
  @_root_.«FourVolumes».«AN05».«singularLocus_conditional» (@_root_.«FourVolumes».«AN05».«reducedGenerators»)
theorem _root_.«FourVolumes».«AN05».«singularRank» : _root_.«FourVolumes».«AN05».«Expected».«singularRank» :=
  @_root_.«FourVolumes».«AN05».«singularRank_conditional» (@_root_.«FourVolumes».«AN05».«reducedRank»)
theorem _root_.«FourVolumes».«AN05».«spaceSingularLocus» : _root_.«FourVolumes».«AN05».«Expected».«spaceSingularLocus».{v8_closure_309c711e33d8075f_u0} :=
  @_root_.«FourVolumes».«AN05».«spaceSingularLocus_conditional».{v8_closure_309c711e33d8075f_u0} (@_root_.«FourVolumes».«AN05».«reducedGenerators») (@_root_.«FourVolumes».«AN05».«reducedQuotientIff»)
