import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.BFlagPermutations

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
namespace JointTopology.Bundles.TorusLines
open Frames Specs.Geo0702.Core.Principal

private def axes (K : Type) [RCLike K] {r : ℕ} (σ : Equiv.Perm (Fin r)) :
    isometryGroup K r :=
  ⟨{ toFun := fun v j => v (σ.symm j)
     invFun := fun v j => v (σ j)
     left_inv := by intro v; funext j; simp
     right_inv := by intro v; funext j; simp
     map_add' := by intros; rfl
     map_smul' := by intros; rfl }, by
    intro v w
    exact Equiv.sum_comp σ.symm (fun j => star (v j) * w j)⟩

private lemma one_ext {K : Type} [RCLike K] (x y : E K 1)
    (h : x.eval (fun _ => 1) = y.eval (fun _ => 1)) : x = y := by
  have e : x.eval = y.eval := by
    apply LinearMap.ext
    intro v
    have hv : v = v 0 • (fun _ => 1 : Std K 1) := by
      funext i
      simp [Subsingleton.elim i 0]
    rw [hv, map_smul, map_smul, h]
  cases x
  cases y
  congr

theorem permutations : permutationsType := by
  intro K _ r _ P Q U V m L D f a _ hQ hU hG _ _ hc p hp σ
  obtain ⟨⟨δ,_,hd,ha⟩,hq,hor,hb⟩ := hG
  let s := axes K σ
  have commute (g : T K r) : δ g * s = s * δ (fun i => g (σ i)) := by
    apply Subtype.ext
    apply LinearEquiv.ext
    intro v
    funext j
    change (δ g).val (s.val v) j = (δ (fun i => g (σ i))).val v (σ.symm j)
    rw [hd,hd,σ.apply_symm_apply]
    rfl
  let b : C(E K r, Flag V) := ⟨fun x => D.proj (U.action.act x s),
    D.continuous_proj.comp (U.continuous_action.comp
      (continuous_id.prodMk continuous_const))⟩
  let π : C(E K r, Flag V) := ⟨D.proj,D.continuous_proj⟩
  have hπ : Topology.IsQuotientMap π := hq
  have H : Function.FactorsThrough b π := by
    intro x y e
    obtain ⟨g,rfl⟩ := (hor x y).mp e
    change D.proj (U.action.act x s) = D.proj (U.action.act (D.action.act x g) s)
    rw [ha,U.action.act_mul,commute,← U.action.act_mul,← ha,D.proj_act]
  let t := hπ.lift b H
  have ht (x) : b x = t (π x) := DFunLike.congr_fun (hπ.lift_comp b H).symm x
  change ∀ x, D.proj (U.action.act x s) = t (D.proj x) at ht
  refine ⟨t,?_,?_⟩
  · apply ContinuousMap.ext
    intro y
    obtain ⟨x,rfl⟩ := hq.surjective y
    rw [ContinuousMap.comp_apply,← ht,hp,hp,(hb _).1,(hb _).1,U.proj_act]
  · intro y i
    obtain ⟨x,rfl⟩ := hq.surjective y
    rw [← ht,← a.over_base,← a.over_base,hQ.1]
    apply congrArg P.proj
    apply one_ext
    rw [hc,hc,hU.2.1]
    change x.eval (s.val (Pi.single i 1)) = x.eval (Pi.single (σ i) 1)
    congr 1
    funext j
    change (Pi.single i 1 : Std K r) (σ.symm j) = _
    simp [Pi.single_apply,Equiv.symm_apply_eq]
end JointTopology.Bundles.TorusLines
