import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.EquivariantSmoothTransfer
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.ResultD01_02

noncomputable section
namespace IndexGeometry.GEO12.Equivariant
variable {G X Y E F : Type} [Group G] [AddCommGroup X] [Module ℂ X]
  [AddCommGroup Y] [Module ℂ Y]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  {P : X →ₗ[ℂ] Y} {T : E →L[ℂ] F}

private lemma eigDim (e : X ≃ₗ[ℂ] Y) (f : Module.End ℂ X) (h : Module.End ℂ Y)
    (he : ∀ x, e (f x) = h (e x)) (z : ℂ) :
    Module.finrank ℂ (Module.End.eigenspace f z) =
    Module.finrank ℂ (Module.End.eigenspace h z) := by
  refine (e.ofSubmodules _ _ ?_).finrank_eq
  ext y
  obtain ⟨x,rfl⟩ := e.surjective y
  rw [Submodule.mem_map_equiv, LinearEquiv.symm_apply_apply,
    Module.End.mem_eigenspace_iff, Module.End.mem_eigenspace_iff, ← he, ← map_smul,
    e.injective.eq_iff]

omit [CompleteSpace E] [CompleteSpace F] in
private lemma kernelDim {A : Action G E} {B : Action G F} (h : Intertwines A B T)
    (g : G) (z : ℂ) :
    (Module.finrank ℂ (Module.End.eigenspace (kernelRep h g) z) : ℤ) =
      multiplicity T (A g) z := by
  have hw (x : E) : x ∈ weight (A g) z ↔ A g x = z • x := sub_eq_zero
  let e : (T.comp (weight (A g) z).subtypeL).ker ≃ₗ[ℂ]
      Module.End.eigenspace (kernelRep h g) z := {
    toFun x := ⟨⟨x.val.val,x.property⟩, Module.End.mem_eigenspace_iff.mpr
      (Subtype.ext ((hw _).mp x.val.property))⟩
    invFun x := ⟨⟨x.val.val, (hw _).mpr (congrArg (fun v : T.ker => (v : E))
      (Module.End.mem_eigenspace_iff.mp x.property))⟩,x.val.property⟩
    map_add' _ _ := rfl
    map_smul' _ _ := rfl
    left_inv _ := rfl
    right_inv _ := rfl }
  exact congrArg Nat.cast e.finrank_eq.symm

namespace RegularModel
variable (M : RegularModel G P T)
include M

private lemma kerComparison :
    ∃ e : LinearMap.ker P ≃ₗ[ℂ] T.ker,
      ∀ g x, e (M.onKer g x) = kernelRep M.inter g (e x) := by
  let k := M.i.restrict (p := LinearMap.ker P) (q := T.ker) (by
    intro x hx
    change T (M.i x) = 0
    rw [M.extend,show P x = 0 from hx,map_zero])
  have hb : Function.Bijective k := by
    refine ⟨fun _ _ h => Subtype.ext (M.injI (congrArg Subtype.val h)), ?_⟩
    intro y
    obtain ⟨x,hx⟩ := M.regular y ⟨0, (map_zero M.j).trans
      (show T y = 0 from y.property).symm⟩
    have hp : P x = 0 := M.injJ (by rw [← M.extend,hx,map_zero]; exact y.property)
    exact ⟨⟨x,hp⟩,Subtype.ext hx⟩
  exact ⟨LinearEquiv.ofBijective k hb, fun g x => Subtype.ext (M.equivI g x)⟩

omit [CompleteSpace E] [CompleteSpace F] in
private lemma quotientComparison :
    ∃ e : (Y ⧸ LinearMap.range P) ≃ₗ[ℂ] (F ⧸ T.range),
      ∀ y, e ((LinearMap.range P).mkQ y) = T.range.mkQ (M.j y) := by
  let q := T.range.mkQ.comp M.j
  have ker : LinearMap.ker q = LinearMap.range P := by
    ext y
    change T.range.mkQ (M.j y) = 0 ↔ _
    rw [Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
    constructor
    · rintro ⟨x,hx⟩
      obtain ⟨u,hu⟩ := M.regular x ⟨y,hx.symm⟩
      exact ⟨u,M.injJ (by rw [← M.extend,hu]; exact hx)⟩
    · rintro ⟨u,rfl⟩
      exact ⟨M.i u,M.extend u⟩
  have hd : DenseRange q :=
    T.range.mkQ_surjective.denseRange.comp M.denseJ T.range.continuous_mkQ
  have : IsClosed (T.range : Set F) := M.fred.1
  have : FiniteDimensional ℂ (F ⧸ T.range) := M.fred.2.2
  have sur : Function.Surjective q := by
    intro y
    change y ∈ (LinearMap.range q : Set (F ⧸ T.range))
    rw [← (LinearMap.range q).closed_of_finiteDimensional.closure_eq]
    exact hd y
  rw [← ker]
  exact ⟨q.quotKerEquivOfSurjective sur,fun _ => rfl⟩

private lemma cokerComparison :
    ∃ e : (Y ⧸ LinearMap.range P) ≃ₗ[ℂ] T.adjoint.ker,
      ∀ g x, e (M.onCoker g x) = kernelRep M.inter.adjoint g (e x) := by
  obtain ⟨q,hq⟩ := M.quotientComparison
  have : CompleteSpace T.range := M.fred.1.completeSpace_coe
  have hc : IsCompl T.range T.adjoint.ker := by
    rw [← T.orthogonal_range]
    exact T.range.isCompl_orthogonal
  let r := T.range.quotientEquivOfIsCompl T.adjoint.ker hc
  refine ⟨q.trans r, ?_⟩
  intro g x
  obtain ⟨y,rfl⟩ := (LinearMap.range P).mkQ_surjective x
  let b := T.range.mapQ T.range (M.B g).toLinearEquiv.toLinearMap (by
    rintro _ ⟨u,rfl⟩
    exact ⟨_,M.inter g u⟩)
  change r (q ((LinearMap.range P).mkQ (M.dst g y))) =
    kernelRep M.inter.adjoint g (r (q ((LinearMap.range P).mkQ y)))
  rw [hq,hq,M.equivJ]
  apply r.symm.injective
  rw [LinearEquiv.symm_apply_apply]
  exact congrArg b (r.symm_apply_apply (T.range.mkQ (M.j y))).symm
end RegularModel

theorem smoothComparison : Spec.smoothComparison := by
  intro G X Y E F _ _ _ _ _ _ _ _ _ _ _ P T M
  obtain ⟨e,he⟩ := M.kerComparison
  obtain ⟨f,hf⟩ := M.cokerComparison
  refine ⟨⟨e,he⟩,⟨f,hf⟩,?_⟩
  funext g z
  unfold RegularModel.smoothIndex index
  rw [eigDim e _ _ (he g) z, eigDim f _ _ (hf g) z,
    kernelDim M.inter, kernelDim M.inter.adjoint]

open D01_02.Transfer
variable {U V H K : Type} [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  {Q : U →ₗ[ℂ] V} {S : H →L[ℂ] K}

/-- Only the forward map needs to intertwine the actions. The two exterior
conditions make its induced maps invertible on kernel and cokernel. -/
theorem smoothTransfer (M : RegularModel G P T) (N : RegularModel G Q S)
    (a : Map P Q) (b : Map Q P)
    (ha : ∀ g x, a.src (M.src g x) = N.src g (a.src x))
    (hc : ∀ g y, a.dst (M.dst g y) = N.dst g (a.dst y))
    (k : Map.Exterior a b) (l : Map.Exterior b a) :
    index M.A M.B T M.fred M.inter = index N.A N.B S N.fred N.inter := by
  rw [← (smoothComparison M).2.2, ← (smoothComparison N).2.2]
  let e := LinearEquiv.ofBijective a.kerMap
    ⟨(Map.ker_left a b k).injective,(Map.ker_left b a l).surjective⟩
  let f := LinearEquiv.ofBijective a.cokerMap
    ⟨(Map.coker_left a b k).injective,(Map.coker_left b a l).surjective⟩
  funext g z
  have he (x : LinearMap.ker P) : e (M.onKer g x) = N.onKer g (e x) :=
    Subtype.ext (ha g x)
  have hf (y : Y ⧸ LinearMap.range P) : f (M.onCoker g y) = N.onCoker g (f y) := by
    obtain ⟨v,rfl⟩ := (LinearMap.range P).mkQ_surjective y
    exact congrArg (LinearMap.range Q).mkQ (hc g v)
  unfold RegularModel.smoothIndex
  rw [eigDim e _ _ he z, eigDim f _ _ hf z]

theorem smoothTransferUnbundled : Spec.smoothTransfer := by
  intro G X Y E F U V H K _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    P T Q S M N a c b d ac bd ha hc k₁ k₂ l₁ l₂
  exact smoothTransfer M N ⟨a,c,ac⟩ ⟨b,d,bd⟩ ha hc ⟨k₁,k₂⟩ ⟨l₁,l₂⟩

end IndexGeometry.GEO12.Equivariant
