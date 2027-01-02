import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.Support.SuspendedMatrices
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.AN10.D01.Basics
import Mathlib.Topology.ContinuousMap.Units

noncomputable section
namespace IndexGeometry.AN10.SuspendedMatrices
open StableData.Spec Suspension.Spec StableOperations D01.Basics
open Spec (T)
open scoped Ring CStarAlgebra
universe u
set_option maxHeartbeats 320000
variable {A : Type u} [NonUnitalCStarAlgebra A] {n : ℕ}

def bundle {D B : Type*} [CStarAlgebra D] [CStarAlgebra B]
    (e : T → D →⋆ₐ[ℂ] B) (h : ∀ x, Continuous fun t => e t x) :
    D →⋆ₐ[ℂ] C(T,B) where
  toFun x := ⟨_,h x⟩
  map_one' := ContinuousMap.ext fun t => map_one (e t)
  map_zero' := ContinuousMap.ext fun t => map_zero (e t)
  map_mul' x y := ContinuousMap.ext fun t => map_mul (e t) x y
  map_add' x y := ContinuousMap.ext fun t => map_add (e t) x y
  map_star' x := ContinuousMap.ext fun t => map_star (e t) x
  commutes' c := ContinuousMap.ext fun t => (e t).commutes c

def ev (t : T) : SA A →⋆ₙₐ[ℂ] A where
  toFun x := x.val t
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  map_smul' _ _ := rfl
  map_star' _ := rfl

abbrev evU (t : T) : U (SA A) →⋆ₐ[ℂ] U A := Unitization.starMap (ev t)

lemma coords (x : U (SA A)) (t : T) :
    (evU t x).fst = x.fst ∧ (evU t x).snd = x.snd.val t := by
  simp [evU,Unitization.starMap_apply,Unitization.algebraMap_eq_inl,ev]
  rfl

lemma evC (x : U (SA A)) : Continuous fun t => evU t x := by
  simp only [evU,Unitization.starMap_apply]
  exact continuous_const.add (Unitization.continuous_inr.comp x.snd.val.continuous)

def eval : U (SA A) →⋆ₐ[ℂ] C(T,U A) := bundle evU evC

lemma evExt {x y : U (SA A)} (h : ∀ t, evU t x = evU t y) : x = y := by
  apply Unitization.ext
  · rw [← (coords x 0).1, h, (coords y 0).1]
  · apply Subtype.ext
    apply ContinuousMap.ext
    intro t
    rw [← (coords x t).2, h, (coords y t).2]

lemma ends (x : U (SA A)) (t : T) (ht : t ∈ ({0,1} : Set T)) :
    evU t x = algebraMap ℂ (U A) x.fst :=
  Unitization.ext (coords x t).1 ((coords x t).2.trans (x.snd.property t ht))

lemma liftEntry (f : T → U A) (hf : Continuous f) (c : ℂ) (hc : ∀ t, (f t).fst = c)
    (he : ∀ t ∈ ({0,1} : Set T), f t = algebraMap ℂ (U A) c) :
    ∃ x : U (SA A), x.fst = c ∧ ∀ t, evU t x = f t := by
  let a : SA A := ⟨⟨fun t => (f t).snd, Unitization.continuous_snd.comp hf⟩,
    fun t ht => by change (f t).snd = 0; rw [he t ht]; rfl⟩
  let x : U (SA A) := Unitization.mk (c,a)
  exact ⟨x,rfl,fun t => Unitization.ext ((coords x t).1.trans (hc t).symm) (coords x t).2⟩

theorem functions : Spec.functions.{u} := by
  intro A _
  refine ⟨eval,NonUnitalStarAlgHom.isometry _ ?_,coords,?_⟩
  · exact fun x y h => evExt fun t => DFunLike.congr_fun h t
  · intro f
    constructor
    · rintro ⟨x,rfl⟩
      exact ⟨x.fst,fun t => (coords x t).1,ends x⟩
    · rintro ⟨c,h,k⟩
      obtain ⟨x,_,e⟩ := liftEntry f f.continuous c h k
      exact ⟨x,ContinuousMap.ext e⟩

def atTime (n : ℕ) (t : T) : AugMat (SA A) n →⋆ₐ[ℂ] AugMat A n where
  toFun := amp (unitMap (ev (A:=A) t))
  map_one' := ampOne (n:=n) (ev (A:=A) t)
  map_zero' := map_zero (amp (n:=n) (unitMap (ev (A:=A) t)))
  map_mul' := map_mul (amp (n:=n) (unitMap (ev (A:=A) t)))
  map_add' := map_add (amp (n:=n) (unitMap (ev (A:=A) t)))
  map_star' := map_star (amp (n:=n) (unitMap (ev (A:=A) t)))
  commutes' c := by
    apply CStarMatrix.ext
    intro i j
    change evU t ((algebraMap ℂ (AugMat (SA A) n) c) i j) = _
    simp only [CStarMatrix.algebraMap_apply]
    split
    · exact (evU (A:=A) t).commutes c
    · exact map_zero (evU (A:=A) t)

def loops (n : ℕ) : AugMat (SA A) n →⋆ₐ[ℂ] C(T,AugMat A n) :=
  bundle (atTime n) fun x => by
    change Continuous (fun t : T => fun i j : Fin n => evU t (x i j))
    exact continuous_pi fun i => continuous_pi fun j => evC _

lemma loopExt {x y : AugMat (SA A) n} (h : ∀ t, atTime n t x = atTime n t y) : x = y :=
  CStarMatrix.ext fun i j => evExt fun t =>
    congrArg (fun z : AugMat A n => z i j) (h t)

lemma iso (A : Type u) [NonUnitalCStarAlgebra A] (n : ℕ) :
    Isometry (loops (A:=A) n) :=
  NonUnitalStarAlgHom.isometry _ fun _ _ h => loopExt fun t => DFunLike.congr_fun h t

lemma endpoint (x : AugMat (SA A) n) (t : T) (ht : t ∈ ({0,1} : Set T)) :
    atTime n t x = scalarLift A (eps x) :=
  CStarMatrix.ext fun i j => ends (x i j) t ht

lemma fiber (P : Mat ℂ n) (f : C(T,AugMat A n)) :
    (∃ x, scalarPart (SA A) x = P ∧ loops n x = f) ↔
    (∀ t, scalarPart A (f t) = P) ∧ ∀ t ∈ ({0,1} : Set T), f t = scalarLift A P := by
  constructor
  · rintro ⟨x,rfl,rfl⟩
    exact ⟨fun t => epsAmp (ev (A:=A) t) x,endpoint x⟩
  · rintro ⟨s,b⟩
    have h (i j : Fin n) := liftEntry (fun t => f t i j)
      (show Continuous (fun t => f t i j) from
        (continuous_apply j).comp ((continuous_apply i).comp
          (show Continuous (fun t => fun k l => f t k l) from f.continuous))) (P i j)
      (fun t => congrArg (fun z : Mat ℂ n => z i j) (s t))
      (fun t ht => congrArg (fun z : AugMat A n => z i j) (b t ht))
    choose x hx k using h
    exact ⟨CStarMatrix.ofMatrix x,CStarMatrix.ext hx,
      ContinuousMap.ext fun t => CStarMatrix.ext fun i j => k i j t⟩

lemma scalarAt (x : AugMat (SA A) n) (t : T) :
    eps (atTime n t x) = eps x := epsAmp (ev (A:=A) t) x

lemma invertible (x : AugMat (SA A) n) :
    RelativeInvertible (SA A) x ↔ ∀ t, RelativeInvertible A (atTime n t x) := by
  constructor
  · exact fun h t => ⟨h.1.map (atTime n t),(scalarAt x t).trans h.2⟩
  intro h
  have s : eps x = 1 := (scalarAt x 0).symm.trans (h 0).2
  have hu : IsUnit (loops n x) :=
    (ContinuousMap.isUnit_iff_forall_isUnit _).mpr fun t => (h t).1
  obtain ⟨g,hg,gh⟩ := isUnit_iff_exists.mp hu
  have a (t : T) : atTime n t x * g t = 1 := DFunLike.congr_fun hg t
  have c (t : T) : eps (g t) = 1 := by
    have e := congrArg eps (a t)
    rwa [eps_mul,scalarAt,s,one_mul,eps_one] at e
  have d (t : T) (ht : t ∈ ({0,1} : Set T)) : g t = scalarLift A (1 : Mat ℂ n) := by
    have e := a t
    have l : scalarLift A (1 : Mat ℂ n) = 1 := ProjectionNormal.liftOne
    rw [endpoint x t ht,s,l,one_mul] at e
    exact e.trans l.symm
  obtain ⟨y,_,rfl⟩ := (fiber 1 g).mpr ⟨c,d⟩
  exact ⟨isUnit_iff_exists.mpr ⟨y,(iso A n).injective (by rw [map_mul,map_one,hg]),
    (iso A n).injective (by rw [map_mul,map_one,gh])⟩,s⟩

lemma unitaryAt (x : AugMat (SA A) n) :
    RelativeUnitary (SA A) x ↔ ∀ t, RelativeUnitary A (atTime n t x) := by
  constructor
  · exact fun h t => ampU (ev (A:=A) t) h
  · intro h
    refine ⟨⟨loopExt fun t => ?_,loopExt fun t => ?_⟩,(scalarAt x 0).symm.trans (h 0).2⟩
    · rw [map_mul,map_star,map_one]; exact (h t).1.1
    · rw [map_mul,map_star,map_one]; exact (h t).1.2

lemma projectionAt (x : AugMat (SA A) n) :
    Projection (U (SA A)) x ↔ ∀ t, Projection (U A) (atTime n t x) := by
  constructor
  · exact fun h t => ampP (unitMap (ev (A:=A) t)) h
  · intro h
    refine ⟨loopExt fun t => ?_,loopExt fun t => ?_⟩
    · rw [map_star]; exact (h t).1
    · rw [map_mul]; exact (h t).2

theorem matrices : Spec.matrices.{u} := by
  intro A _
  refine ⟨loops,iso A,fun _ x t i j => coords (x i j) t,fun _ => fiber,
    fun n P t => CStarMatrix.ext fun i j => (evU (A:=A) t).commutes (P i j),
    fun _ x => ⟨unitaryAt x,invertible x,projectionAt x⟩,
    fun _ _ x y t => ampB (unitMap (ev (A:=A) t)) x y,
    fun _ _ h x t => ⟨ampIdPad (ev (A:=A) t) h x,ampPad (unitMap (ev (A:=A) t)) h x⟩,?_⟩
  intro n p
  constructor
  · intro h
    exact ContinuousMap.continuous_uncurry_of_continuous
      (⟨_,(iso A n).continuous.comp h⟩ : C(T,C(T,AugMat A n)))
  · intro h
    exact (iso A n).isEmbedding.continuous_iff.mpr
      (ContinuousMap.continuous_of_continuous_uncurry _ h)

section Ordinary
open InvertiblePicture
attribute [local instance] CStarAlgebra.spectralOrder CStarAlgebra.spectralOrderedRing
variable {C : Type u} [CStarAlgebra C]

def splitMatrix (C : Type u) [CStarAlgebra C] (n : ℕ) :
    AugMat C n ≃⋆ₐ[ℂ] (Mat C n × Mat ℂ n) :=
  StarAlgEquiv.ofBijective
    ((amp (n:=n) (firstMap C)).prod (ep C n).toNonUnitalStarAlgHom) (by
      constructor
      · intro x y e
        exact split_ext (congrArg Prod.fst e) (congrArg Prod.snd e)
      · rintro ⟨x,p⟩
        refine ⟨CStarMatrix.ofMatrix (fun i j => (coord C).symm (x i j,p i j)),Prod.ext ?_ ?_⟩
        · exact CStarMatrix.ext fun i j =>
            congrArg Prod.fst ((coord C).apply_symm_apply (x i j,p i j))
        · apply CStarMatrix.ext
          intro i j
          have h := congrArg Prod.snd ((coord C).apply_symm_apply (x i j,p i j))
          rw [coord_apply] at h
          exact h)

lemma splitProjection (x : AugMat C n) :
    Projection (U C) x ↔ Projection C (down x) ∧ Projection ℂ (eps x) := by
  constructor
  · exact fun h => ⟨ampP (firstMap C) h,ProjectionNormal.epsP h⟩
  · rintro ⟨h,k⟩
    exact ⟨split_ext ((ds x).trans h.1) ((eps_star x).trans k.1),
      split_ext ((dm x x).trans h.2) ((eps_mul x x).trans k.2)⟩

lemma splitUnit (x : AugMat C n) (h : eps x = 1) :
    (RelativeUnitary C x ↔ down x ∈ unitary _) ∧
    (RelativeInvertible C x ↔ IsUnit (down x)) := by
  refine ⟨⟨fun a => downR a,fun a => ?_⟩,⟨fun a => downI a,fun a => ?_⟩⟩
  · have e := upR a
    rwa [ud h] at e
  · have e := upI a
    rwa [ud h] at e

theorem ordinary : Spec.ordinary.{u} := by
  intro C _
  refine ⟨splitMatrix C,fun n => StarAlgEquiv.isometry _,?_,?_,
    fun _ x => splitUnit x,fun _ x => splitProjection x,
    fun _ _ x y => db x y,?_⟩
  · intro n x
    apply Prod.ext
    · apply CStarMatrix.ext
      intro i j
      change (coord C (x i j)).1 = _
      rw [coord_apply]
      rfl
    · rfl
  · intro n P
    apply CStarMatrix.ext
    intro i j
    change (coord C (algebraMap ℂ (U C) (P i j))).1 = algebraMap ℂ C (P i j)
    rw [coord_apply]
    change (0 : C) + P i j • (1 : C) = _
    rw [zero_add,Algebra.smul_def,mul_one]
  · intro m n h x
    refine ⟨?_,ampPad (firstMap C) h x⟩
    have e := db x (1 : AugMat C (n-m))
    rw [d1] at e
    exact congrArg (trM (Nat.add_sub_of_le h)) e

/-- Lift an ordinary based homotopy with fixed scalar matrix. Families constant
in the first variable give the lift of a single ordinary loop. -/
lemma liftOrdinary (P : Mat ℂ n) (f : T × T → Mat C n) (hf : Continuous f)
    (hb : ∀ s t, t ∈ ({0,1} : Set T) → f (s,t) = amplify (algebraMap ℂ C) P) :
    ∃! p : T → AugMat (SA C) n, Continuous p ∧
      (∀ s, eps (p s) = P) ∧ ∀ s t, down (atTime n t (p s)) = f (s,t) := by
  let D := splitMatrix C n
  let g := fun st : T × T => D.symm (f st,P)
  have cg : Continuous g :=
    (StarAlgEquiv.isometry D.symm).continuous.comp (hf.prodMk continuous_const)
  have eq (s t : T) : D (g (s,t)) = (f (s,t),P) := D.apply_symm_apply _
  have bd (s t : T) (ht : t ∈ ({0,1} : Set T)) : g (s,t) = scalarLift C P := by
    apply D.injective
    change D (g (s,t)) = D (scalarLift C P)
    rw [eq,hb s t ht]
    apply Prod.ext
    · apply CStarMatrix.ext
      intro i j
      change algebraMap ℂ C (P i j) = (coord C (algebraMap ℂ (U C) (P i j))).1
      rw [coord_apply]
      change _ = (0 : C) + P i j • (1 : C)
      rw [zero_add,Algebra.smul_def,mul_one]
    · rfl
  let G (s : T) : C(T,AugMat C n) :=
    ⟨fun t => g (s,t),cg.comp (continuous_const.prodMk continuous_id)⟩
  have lift (s : T) := (fiber P (G s)).mpr
    ⟨fun t => congrArg Prod.snd (eq s t),bd s⟩
  choose p hp ep using lift
  have cp : Continuous p := by
    apply (iso C n).isEmbedding.continuous_iff.mpr
    change Continuous (fun s => loops n (p s))
    simp only [ep]
    exact ContinuousMap.continuous_of_continuous_uncurry G cg
  have d (s t : T) : down (atTime n t (p s)) = f (s,t) := by
    change down (loops n (p s) t) = _
    rw [ep]
    exact congrArg Prod.fst (eq s t)
  refine ⟨p,⟨cp,hp,d⟩,?_⟩
  rintro q ⟨_,hq,dq⟩
  funext s
  apply loopExt
  intro t
  apply split_ext
  · rw [dq,d]
  · rw [scalarAt,scalarAt,hq]
    exact (hp s).symm

end Ordinary
end IndexGeometry.AN10.SuspendedMatrices
