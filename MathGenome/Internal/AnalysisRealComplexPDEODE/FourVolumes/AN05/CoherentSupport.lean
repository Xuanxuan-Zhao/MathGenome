import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.CoherentSupport
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.Sheaves
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.RingTheory.LocalRing.Basic

noncomputable section
open CategoryTheory TopologicalSpace Opposite TopCat.Presheaf Matrix
universe u
namespace FourVolumes.AN05.CoherentSupport
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000
variable {b m : ℕ}

lemma unitMinor {R : Type*} [CommRing R] [IsLocalRing R]
    (r : Fin m → Fin b → R)
    (span : ∀ i, ∃ c : Fin m → R, ∑ j, c j • r j = (1 : Matrix (Fin b) (Fin b) R) i) :
    ∃ e : Fin b ↪ Fin m, IsUnit (Matrix.of fun i => r (e i)).det := by
  choose c hc using span
  let D := (detRowAlternating : (Fin b → R) [⋀^Fin b]→ₗ[R] R).toMultilinearMap
  have h : IsUnit (D fun i => ∑ j, c i j • r j) := by
    simp_rw [hc]
    change IsUnit (1 : Matrix (Fin b) (Fin b) R).det
    rw [det_one]
    exact isUnit_one
  rw [D.map_sum (α := fun _ => Fin m) (fun i j => c i j • r j)] at h
  obtain ⟨f,_,hf⟩ := IsLocalRing.exists_of_isUnit_sum h
  rw [D.map_smul_univ (fun i => c i (f i)) (fun i => r (f i)), smul_eq_mul] at hf
  have hu : IsUnit (Matrix.of fun i => r (f i)).det := isUnit_of_mul_isUnit_right hf
  refine ⟨⟨f, ?_⟩, hu⟩
  intro i j hij
  by_contra hn
  exact hu.ne_zero (det_zero_of_row_eq hn (congrArg r hij))

lemma killed {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (L : (Fin b → R) →ₗ[R] M) (B : Matrix (Fin b) (Fin b) R)
    (h : ∀ i, L (B i) = 0) (a : Fin b → R) : B.det • L a = 0 := by
  have z : L ((a ᵥ* B.adjugate) ᵥ* B) = 0 := by
    rw [vecMul_eq_sum, map_sum]
    simp [h]
  rwa [vecMul_vecMul, adjugate_mul, vecMul_smul, vecMul_one, map_smul] at z

variable {X : TopCat.{u}} (A : ComplexSpace X) {U V : Opens X}

private abbrev sectionsComm (U : Opens X) : CommRing (Scalars A.ring U) :=
  { (inferInstance : Ring (Scalars A.ring U)) with mul_comm := A.comm U }

private lemma stalkComm (x : X) (a b : analyticStalk A.ring x) : a * b = b * a := by
  obtain ⟨_,e,h⟩ := A.cover x
  obtain ⟨s,rfl⟩ := e.onto ⟨x,h⟩ a
  obtain ⟨t,rfl⟩ := e.onto ⟨x,h⟩ b
  rw [← map_mul, ← map_mul, mul_comm]

private lemma unitNear (s : Scalars A.ring V) (x : X) (hx : x ∈ V)
    (h : IsUnit (germ A.ring.obj V x hx s)) :
    ∃ (W : Opens X) (k : W ≤ V), x ∈ W ∧ IsUnit (A.ring.obj.map (homOfLE k).op s) := by
  obtain ⟨g, hg⟩ := h.exists_right_inv
  obtain ⟨T,k,ht,t,rfl⟩ := exists_le_germ_eq A.ring.obj g hx
  have he : germ A.ring.obj T x ht (A.ring.obj.map (homOfLE k).op s * t) =
      germ A.ring.obj T x ht 1 := by
    rwa [map_mul, map_one, germ_res_apply]
  obtain ⟨W,hw,i,j,eq⟩ := germ_eq A.ring.obj x ht ht _ _ he
  refine ⟨W,(leOfHom i).trans k,hw,?_⟩
  rw [map_mul, map_one, ← ConcreteCategory.comp_apply, ← Functor.map_comp] at eq
  let _ := sectionsComm A W
  exact IsUnit.of_mul_eq_one _ eq

private lemma zeroOfUnit (F : Modules A.ring) (s : Fin b → Sections F U) (h : V ≤ U)
    (r : Fin m → ↥(relations F s h)) (gen : generates F s) (y : V)
    (e : Fin b ↪ Fin m)
    (hu : IsUnit (germ A.ring.obj V y.val y.property (relationMinor A (fun j => (r j).val) e))) :
    Subsingleton ↥((underlying F).presheaf.stalk y.val) := by
  obtain ⟨W,k,hw,hunit⟩ := unitNear A _ _ _ hu
  let P := (underlying F).presheaf
  suffices hz : ∀ t : P.stalk y.val, t = 0 from ⟨fun a b => (hz a).trans (hz b).symm⟩
  intro t
  obtain ⟨T,l,ht,u,rfl⟩ := exists_le_germ_eq P t hw
  obtain ⟨Z,q,hz,a,ha⟩ := gen T (l.trans (k.trans h)) u y.val ht
  let v := q.trans (l.trans k)
  let _ := sectionsComm A V
  let _ := sectionsComm A Z
  let B : Matrix (Fin b) (Fin b) (Scalars A.ring V) := Matrix.of fun i => (r (e i)).val
  let f := (A.ring.obj.map (homOfLE v).op).hom
  have hd : IsUnit (f.mapMatrix B).det := by
    rw [← RingHom.map_det]
    have hh := hunit.map (A.ring.obj.map (homOfLE (q.trans l)).op).hom
    change IsUnit (A.ring.obj.map (homOfLE (q.trans l)).op
      (A.ring.obj.map (homOfLE k).op B.det)) at hh
    rw [← ConcreteCategory.comp_apply, ← Functor.map_comp] at hh
    exact hh
  have he : familyMap F s (v.trans h) a = 0 := by
    apply hd.smul_eq_zero.mp
    exact killed _ _ (fun i => relations_restrict F s h v _ (r (e i)).property) a
  have eq : P.map (homOfLE q).op u = 0 := ha.symm.trans he
  rw [← germ_res_apply P (homOfLE q) y.val hz u, eq, map_zero]

theorem supportByMinors : Expected.supportByMinors.{u} := by
  intro X A F U V b m s h r gen rel y
  constructor
  · intro hnt e hu
    exact (not_nontrivial_iff_subsingleton.mpr (zeroOfUnit A F s h r gen y e hu)) hnt
  intro vanish
  by_contra hn
  let P := (underlying F).presheaf
  have hs : Subsingleton ↥(P.stalk y.val) := not_nontrivial_iff_subsingleton.mp hn
  let _ := sectionsComm A V
  let _ : CommRing (analyticStalk A.ring y.val) :=
    { (inferInstance : Ring (analyticStalk A.ring y.val)) with mul_comm := stalkComm A y.val }
  let _ := A.localRing y.val
  let g := (germ A.ring.obj V y.val y.property).hom
  let rows := fun j i => g ((r j).val i)
  suffices span : ∀ i, ∃ c : Fin m → analyticStalk A.ring y.val,
      ∑ j, c j • rows j = (1 : Matrix (Fin b) (Fin b) (analyticStalk A.ring y.val)) i by
    obtain ⟨e,he⟩ := unitMinor rows span
    apply vanish e
    change IsUnit (g (Matrix.of fun i => (r (e i)).val).det)
    rw [RingHom.map_det]
    exact he
  intro i
  let a := (1 : Matrix (Fin b) (Fin b) (Scalars A.ring V)) i
  obtain ⟨W,hw,k,j,hk⟩ := germ_eq P y.val y.property y.property (familyMap F s h a) 0
    (hs.elim _ _)
  rw [map_zero] at hk
  have hr : restrictTuple A.ring (leOfHom k) a ∈ relations F s ((leOfHom k).trans h) := by
    change familyMap F s _ _ = 0
    rw [← familyMap_restrict]
    exact hk
  obtain ⟨T,l,ht,c,hc⟩ := rel W (leOfHom k) ⟨_,hr⟩ y.val hw
  refine ⟨fun j => germ A.ring.obj T y.val ht (c j), ?_⟩
  funext d
  have eq := congrArg (fun z => germ A.ring.obj T y.val ht (z d)) hc
  dsimp only at eq
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, restrictTuple, map_sum, map_mul,
    germ_res_apply] at eq
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  refine eq.trans ?_
  simp [a, Matrix.one_apply, apply_ite]

theorem closedOfAnalytic {Z : Set X} (ha : SpaceAnalyticSubset A Z) : IsClosed Z := by
  rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
  intro x hx
  obtain ⟨V,hv,b,s,h⟩ := ha x
  have hn : ¬ ∀ i, VanishesAt A (s i) ⟨x,hv⟩ := fun ht => hx ((h ⟨x,hv⟩).mpr ht)
  obtain ⟨i,hi⟩ := not_forall.mp hn
  obtain ⟨W,k,hw,hu⟩ := unitNear A (s i) x hv (not_not.mp hi)
  refine ⟨W,?_,W.isOpen,hw⟩
  intro y hy hzy
  apply (h ⟨y,k hy⟩).mp hzy i
  rw [← germ_res_apply A.ring.obj (homOfLE k) y hy (s i)]
  exact hu.map (germ A.ring.obj W y hy).hom

theorem coherentSupport : Expected.coherentSupport.{u} := by
  classical
  intro X A F hf
  suffices ha : SpaceAnalyticSubset A (moduleSupport F) from ⟨closedOfAnalytic A ha,ha⟩
  intro x
  obtain ⟨U,hx,b,s,gen⟩ := hf.1 x
  obtain ⟨V,h,hv,m,r,rel⟩ := hf.2 U b s x hx
  let E := (Fintype.equivFin (Fin b ↪ Fin m)).symm
  refine ⟨V,hv,_,fun i => relationMinor A (fun j => (r j).val) (E i),fun y => ?_⟩
  exact (supportByMinors A F s h r gen rel y).trans E.surjective.forall

lemma emptyMinor (r : Fin m → Fin 0 → Scalars A.ring V) (e : Fin 0 ↪ Fin m) :
    relationMinor A r e = 1 := by
  let _ := sectionsComm A V
  exact Matrix.det_isEmpty

lemma noGenerators (r : Fin m → Fin 0 → Scalars A.ring V) (y : V) :
    ¬ ∀ e : Fin 0 ↪ Fin m, VanishesAt A (relationMinor A r e) y := by
  intro h
  apply h ⟨Fin.elim0, fun i => Fin.elim0 i⟩
  rw [emptyMinor, map_one]
  exact isUnit_one

lemma tooFewColumns (r : Fin m → Fin b → Scalars A.ring V) (lt : m < b) (y : V) :
    ∀ e : Fin b ↪ Fin m, VanishesAt A (relationMinor A r e) y := by
  intro e
  have le := Fintype.card_le_of_embedding e
  simp only [Fintype.card_fin] at le
  exact (lt.not_ge le).elim

end FourVolumes.AN05.CoherentSupport
