import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.BChernBlockConnection
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BChernDiagonalLie
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.C5_1
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BInvariantRules
import Batteries.Tactic.OpenPrivate

noncomputable section
namespace JointTopology.Bundles.ChernBlockConnection
open SmoothManifolds ModelData TangentData Frames SmoothFrames Specs.Geo0702.Core.Principal
open Specs.Geo0702.Euler.ExteriorCalculus Geo0702.Euler.PfaffianLocalAlgebra
open ChernForm ConnectionCharts InvariantData FormData
open private eval_wedgeProduct eval_degree_cast from
  MathGenome.Internal.RiemannianGeometry02.Geo0702.Euler.PfaffianLocalAlgebra
set_option maxHeartbeats 700000
set_option synthInstance.maxHeartbeats 300000
set_option backward.isDefEq.respectTransparency true

variable {n d k : ℕ} {Y G : Type} [TopologicalSpace Y] [TopologicalSpace G] [Group G]
  {S : Manifold n .euclidean Y} {L : Manifold d .euclidean G} {H : LieStructure L}

def scalar (l : PrincipalLieAlgebra L →ₗ[ℝ] ℝ) (A : LieForm S L k) :
    smoothFormValue S k := ∑ i, l (lieBasisVector L i) • A i

lemma degree_one (Q : homogeneous H 1) (A : LieForm S L 1)
    (l : PrincipalLieAlgebra L →ₗ[ℝ] ℝ) (hl : ∀ w, l w = Q.val w) :
    characteristicForm Q A = scalar l (localCurvature H A) := by
  apply eval_injective
  intro x
  unfold characteristicForm
  rw [eval_degree_cast x (show (∑ _ : Fin 1, (2 : ℕ)) = 2*1 by simp)]
  simp only [polarizedForm,multilinearWedge,scalar,map_sum,map_smul,eval_wedgeProduct]
  refine Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Fin d)) _ _ ?_
  intro j
  have e : j = fun _ => j 0 := by funext i; rw [Subsingleton.elim i 0]
  change _ = l (lieBasisVector L (j 0)) • _
  conv_lhs => rw [e]
  simp only [BInvariant.polarization_diagonal,hl,List.ofFn_succ,List.ofFn_zero,
    List.prod_cons,List.prod_nil,mul_one]
  rfl

lemma scalar_bracket (l : PrincipalLieAlgebra L →ₗ[ℝ] ℝ)
    (hz : ∀ x y, l (principalLieBracket H x y) = 0) (A : LieForm S L 1) :
    scalar l (formBracket H A A) = 0 := by
  have basis (x : PrincipalLieAlgebra L) :
      ∑ t, principalLieCoordinates L x t • lieBasisVector L t = x := by
    apply (principalLieCoordinates L).injective
    ext i
    simp [map_sum,lieBasisVector,Finset.sum_apply,Pi.single_apply]
  have h (i j : Fin d) :
      (∑ t, l (lieBasisVector L t) *
        principalLieCoordinates L (principalLieBracket H (lieBasisVector L i) (lieBasisVector L j)) t)
        = 0 := by
    let b := principalLieBracket H (lieBasisVector L i) (lieBasisVector L j)
    have h' := congrArg l (basis b)
    simp only [map_sum,map_smul,smul_eq_mul,b,hz] at h'
    simpa only [mul_comm] using h'
  simp only [scalar,formBracket,Finset.smul_sum,smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [← Finset.sum_smul,h,zero_smul]

lemma line_derivative (Q : homogeneous H 1) (A : LieForm S L 1)
    (l : PrincipalLieAlgebra L →ₗ[ℝ] ℝ) (hl : ∀ w, l w = Q.val w)
    (hz : ∀ x y, Q.val (principalLieBracket H x y) = 0) :
    exteriorDerivativeValue S 1 (scalar l A) = characteristicForm Q A := by
  have z := scalar_bracket (H := H) l (fun x y => (hl _).trans (hz x y)) A
  rw [degree_one Q A l hl]
  simp only [scalar, map_sum,map_smul,localCurvature,smul_add,Finset.sum_add_distrib]
  conv_rhs => rhs; enter [2,i]; rw [smul_comm]
  rw [← Finset.smul_sum,show ∑ i, l (lieBasisVector L i) • formBracket H A A i = 0 from z,
    smul_zero,add_zero]


def atVector (p : Y) (w : TangentData.TangentSpace S p) : smoothFormValue S 1 →ₗ[ℝ] ℝ where
  toFun α := (AlternatingMap.ofSubsingleton ℝ _ ℝ (0 : Fin 1)).symm
      (ExteriorData.evaluate (TangentData.TangentSpace S p) 1 (α.val p)) w
  map_add' α β := by
    change (AlternatingMap.ofSubsingleton ℝ _ ℝ (0 : Fin 1)).symm
      (ExteriorData.evaluate (TangentData.TangentSpace S p) 1 (α.val p + β.val p)) w = _
    rw [map_add]
    rfl
  map_smul' r α := by
    change (AlternatingMap.ofSubsingleton ℝ _ ℝ (0 : Fin 1)).symm
      (ExteriorData.evaluate (TangentData.TangentSpace S p) 1 (r • α.val p)) w = _
    rw [map_smul]
    rfl

lemma ev_expand {I : Type} [Fintype I] (v : I → PrincipalLieAlgebra L)
    (α : I → smoothFormValue S 1) (p : Y) (w : TangentData.TangentSpace S p) :
    ev (FormRules.expand L v α) p w = ∑ a, atVector p w (α a) • v a := by
  apply (principalLieCoordinates L).injective
  rw [map_sum]
  change principalLieCoordinates L ((principalLieCoordinates L).symm
    (fun i => atVector p w (FormRules.expand L v α i))) = _
  rw [LinearEquiv.apply_symm_apply]
  funext i
  simp only [FormRules.expand,map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  exact Finset.sum_congr rfl (fun _ _ => mul_comm _ _)

lemma ev_scalar (l : PrincipalLieAlgebra L →ₗ[ℝ] ℝ) (A : LieForm S L 1)
    (p : Y) (w : TangentData.TangentSpace S p) :
    atVector p w (scalar l A) = l (ev A p w) := by
  have he : FormRules.expand L (lieBasisVector L) A = A := by
    funext t
    simp [FormRules.expand,lieBasisVector,Pi.single_apply]
  have h := ev_expand (lieBasisVector L) A p w
  rw [he] at h
  rw [h]
  simp only [scalar,map_sum,map_smul,smul_eq_mul]
  exact Finset.sum_congr rfl (fun _ _ => mul_comm _ _)

variable {r : ℕ} {C : Model r} {M : Model 1} {Q : homogeneous M.H 1}
  {ρ : PrincipalLieAlgebra C.L →ₗ[ℝ] Chern.Mat r}
  {v : Fin r → PrincipalLieAlgebra C.L} {l : PrincipalLieAlgebra M.L →ₗ[ℝ] ℝ}

lemma block_curvature (h : ChernDiagonalLie.Laws C M ρ Q v l)
    (A : Fin r → LieForm S M.L 1) :
    localCurvature C.H (FormRules.expand C.L v (fun a => scalar l (A a))) =
      FormRules.expand C.L v (fun a => characteristicForm Q (A a)) := by
  funext i
  let b := fun a => scalar l (A a)
  have z := FormRules.expansion S C.H v v b b i
  simp only [h.commute,map_zero,Pi.zero_apply,zero_smul,Finset.sum_const_zero] at z
  unfold localCurvature
  rw [z,smul_zero,add_zero]
  simp only [FormRules.expand,map_sum,map_smul,line_derivative Q _ l h.value h.kills]

set_option maxHeartbeats 2200000 in
/-- Diagonal blocks are fixed by the adjoint transition. The inhomogeneous
part of the change-of-section formula is precisely the diagonal lift of
the individual Maurer terms, so these locally defined forms glue. -/
theorem result : resultType := by
  intro r hr C M ρ hρ Q hQ n Y P _ _ T Z _ B E ω D ho covers s t matches'
  obtain ⟨v,l,h⟩ := ChernDiagonalLie.result hr C M ρ hρ Q hQ
  let F : Cover B Y := ⟨D,ho,covers,s⟩
  let Ls (a) : Cover (E a) Y := ⟨D,ho,covers,t a⟩
  let A (i : Y) (a : Fin r) := localForm (E a) (ω a) (t a i)
  let b : Family F := fun i => FormRules.expand C.L v (fun a => scalar l (A i a))
  have compat : Compatible F 1 b := by
    intro i j k X _ R x y g hx hy hg he z ξ
    choose u hu ht ha using matches' i j R x y g hx hy hg he
    have acts (q : X) : ChernDiagonalLie.Acts (g q) (fun a => u a q) :=
      fun w a => ha a q w
    let dx := differential R (base F i) x hx z ξ
    let dy := differential R (base F j) y hy z ξ
    have trans (a : Fin r) :
        l (ev (A j a) (y z) dy) =
          l (ev (A i a) (x z) dx) +
          l (theta M.H (u a z) (differential R M.L (u a) (hu a) z ξ)) := by
      have e := (Connections.result.{0,0}.1 (E a) (Ls a)).1 (ω a) i j R
        x y (u a) hx hy (hu a) (ht a) z ξ
      have e' := congrArg l e
      rw [one_smul,map_add,h.invariant _ _ (acts z) a] at e'
      exact e'
    have eval (i) (p : D i) (w : TangentData.TangentSpace (base F i) p) :
        ev (b i) p w = ∑ a, l (ev (A i a) p w) • v a := by
      have hv := ev_expand v (fun a => scalar l (A i a)) p w
      simp only [ev_scalar] at hv
      exact hv
    rw [one_smul,h.maurer R g u hg hu acts z ξ,eval j _ dy,eval i _ dx]
    rw [map_sum (principalAdjoint C.H (g z)⁻¹)]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [map_smul (principalAdjoint C.H (g z)⁻¹),h.fixed _ _ (acts z) a]
    exact (congrArg (fun t : ℝ => t • v a) (trans a)).trans (add_smul _ _ _)
  obtain ⟨η,hη,_⟩ := (Connections.result.{0,0}.1 B F).2 b compat
  refine ⟨η,v,h.diagonal,?_⟩
  intro i
  have he : localForm B η (s i) = b i := hη i
  rw [he]
  exact block_curvature h (A i)

end JointTopology.Bundles.ChernBlockConnection
