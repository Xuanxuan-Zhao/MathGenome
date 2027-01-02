import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.Projectives
import Mathlib.LinearAlgebra.Projection

noncomputable section
namespace IndexGeometry.TOP05.Projectives
open IndexGeometry.TOP05.Complement
variable {X : Type*} [TopologicalSpace X] {N : ℕ}

lemma eval_action (A : C(X, Mat ℂ N)) (v : Columns X N) (x : X) :
    (fun i => (entries A).mulVecLin v i x) = (A x).mulVecLin (fun i => v i x) := by
  funext i
  simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, ContinuousMap.coe_sum,
    Finset.sum_apply, ContinuousMap.mul_apply]
  rfl

lemma eval_square (A : C(X, Mat ℂ N)) (x : X) (i j : Fin N) :
    (entries A * entries A) i j x = (A x * A x) i j := by
  simp only [Matrix.mul_apply, ContinuousMap.coe_sum, Finset.sum_apply, ContinuousMap.mul_apply]
  rfl

theorem sections : sectionsType := by
  intro X _ _ _ N A h
  let e := (entries A).mulVecLin
  have sq : entries A * entries A = entries A := by
    ext i j x
    rw [eval_square, h]
    rfl
  have proj : LinearMap.IsProj (LinearMap.range e) e := by
    refine ⟨fun v => ⟨v,rfl⟩, ?_⟩
    rintro _ ⟨v,rfl⟩
    exact DFunLike.congr_fun (show e.comp e = e by
      unfold e
      rw [← Matrix.mulVecLin_mul, sq]) v
  refine ⟨?_, proj.isCompl, Module.Finite.of_surjective e.rangeRestrict
    (by rintro ⟨_,v,rfl⟩; exact ⟨v,rfl⟩), Module.Projective.of_split
      (LinearMap.range e).subtype proj.codRestrict (LinearMap.ext proj.codRestrict_apply_cod)⟩
  intro s
  constructor
  · rintro ⟨v,rfl⟩ x
    exact ⟨fun i => v i x, (eval_action A v x).symm⟩
  · intro hs
    refine ⟨s, ?_⟩
    funext i
    ext x
    have fix : (A x).mulVecLin (fun j => s j x) = (fun j => s j x) := by
      obtain ⟨v,hv⟩ := hs x
      rw [← hv, Matrix.mulVecLin_apply, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, h]
    exact congrFun ((eval_action A s x).trans fix) i

lemma realizeIdempotent (e : Columns X N →ₗ[C(X, ℂ)] Columns X N) (h : e.comp e = e) :
    ∃ A : C(X, Mat ℂ N), (∀ x, A x * A x = A x) ∧ (entries A).mulVecLin = e := by
  let B := LinearMap.toMatrix' e
  let A : C(X, Mat ℂ N) := ⟨fun x => Matrix.of fun j k => B j k x,
    continuous_matrix fun j k => (B j k).continuous⟩
  have he : entries A = B := by ext j k x; rfl
  have act : (entries A).mulVecLin = e := by
    rw [he, ← Matrix.toLin'_apply', Matrix.toLin'_toMatrix']
  refine ⟨A,?_,act⟩
  have sq : entries A * entries A = entries A := by
    apply Matrix.toLin'.injective
    rw [Matrix.toLin'_mul, Matrix.toLin'_apply', act, h]
  intro x
  ext j k
  rw [← eval_square A x j k, sq]
  rfl

theorem summand_iff [CompactSpace X] [T2Space X] (S : Submodule C(X, ℂ) (Columns X N)) :
    (∃ T, IsCompl S T) ↔
    ∃ A : C(X, Mat ℂ N), (∀ x, A x * A x = A x) ∧ LinearMap.range (entries A).mulVecLin = S := by
  constructor
  · rintro ⟨T,h⟩
    obtain ⟨A,hA,act⟩ := realizeIdempotent (S.projection T h) (by
      apply LinearMap.ext
      intro v
      exact Submodule.projection_apply_of_mem_left h (Submodule.projection_apply_mem h v))
    exact ⟨A,hA,by rw [act, Submodule.range_projection]⟩
  · rintro ⟨A,hA,rfl⟩
    exact ⟨_, (sections A hA).2.1⟩

theorem presentation : presentationType := by
  intro X _ _ _ M _ _
  constructor
  · rintro ⟨hf,hp⟩
    obtain ⟨n,r,hr⟩ := Module.Finite.exists_fin' C(X, ℂ) M
    have top := LinearMap.range_eq_top.mpr hr
    obtain ⟨i,hi⟩ := r.exists_rightInverse_of_surjective top
    obtain ⟨A,hA,act⟩ := realizeIdempotent (i.comp r) (by
      rw [LinearMap.comp_assoc, ← LinearMap.comp_assoc r i r, hi, LinearMap.id_comp])
    refine ⟨n,A,i,r,hA,hi,act.symm,?_⟩
    rw [act, LinearMap.range_comp_of_range_eq_top i top]
  · rintro ⟨n,A,i,r,_,hi,_,_⟩
    exact ⟨Module.Finite.of_surjective r (fun m => ⟨i m, DFunLike.congr_fun hi m⟩),
      Module.Projective.of_split i r hi⟩

end IndexGeometry.TOP05.Projectives
