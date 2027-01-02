import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.SphereMoore
import Mathlib.AlgebraicTopology.DoldKan.Normalized
import Mathlib.AlgebraicTopology.DoldKan.Degeneracies

noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicTopology Opposite
open AlgebraicTopology.NormalizedMooreComplex AlgebraicTopology.DoldKan
open scoped Simplicial
namespace IndexGeometry.TOP05.SphereMoore
open LinearizeSpec
universe u
set_option backward.isDefEq.respectTransparency false

variable {B : Type u} [AddCommGroup B] {X : SSet.{u}} {p : pt ⟶ X}
  (V : SimplicialObject (ModuleCat.{u} ℤ))
  (d : ∀ m, V.obj m ≃+ SumAt B (star p m))

private lemma below (m : ℕ) (h : ∀ y : X.obj (op ⦋m⦌), y = star p _)
    (e : V.obj (op ⦋m⦌) ≃+ SumAt B (star p (op ⦋m⦌))) :
    Subsingleton (V.obj (op ⦋m⦌)) := by
  refine ⟨fun a b => e.injective ?_⟩
  ext i
  exact (i.property (h i.val)).elim

private lemma generator {A : Type u} {s x : A} (hx : x ≠ s)
    (h : ∀ y, y = s ∨ y = x) : Function.Bijective (symbol B s x) := by
  classical
  unfold symbol
  rw [dite_eq_right hx]
  constructor
  · intro a b hab
    change Finsupp.single (⟨x,hx⟩ : {y // y ≠ s}) a = Finsupp.single _ b at hab
    simpa using DFunLike.congr_fun hab ⟨x,hx⟩
  · intro f
    refine ⟨f ⟨x,hx⟩, ?_⟩
    change Finsupp.single _ _ = f
    ext i
    have hi : i = ⟨x,hx⟩ := Subtype.ext ((h i.val).resolve_left i.property)
    rw [hi, Finsupp.single_eq_same]

private abbrev C := (normalizedMooreComplex _).obj V

private lemma fixed (m : ℕ) (z : (C V).X m) :
    (PInfty (X := V)).f m ((objX V m).arrow z) = (objX V m).arrow z := by
  have h := HomologicalComplex.congr_hom (inclusionOfMooreComplexMap_comp_PInfty V) m
  exact ConcreteCategory.congr_hom h z

/- In degrees above the sphere dimension every generator comes from a
   degeneracy. The projector kills those images and fixes Moore chains. -/
private lemma above (m : ℕ)
    (h : ∀ y : X.obj (op ⦋m+1⦌),
      ∃ (i : Fin (m+1)) (a : X.obj (op ⦋m⦌)), X.σ i a = y)
    (hd : ∀ {a b} (f : a ⟶ b) (v : V.obj a),
      d b (V.map f v) = push B _ _ (X.map f) (d a v)) :
    Subsingleton ((C V).X (m+1)) := by
  let P : V.obj (op ⦋m+1⦌) ⟶ V.obj (op ⦋m+1⦌) := (PInfty (X := V)).f (m+1)
  have kill (w : SumAt B (star p (op ⦋m+1⦌))) : P ((d _).symm w) = 0 := by
    induction w using Finsupp.induction with
    | zero => simp
    | single_add j b w _ _ ih =>
      rw [map_add, map_add, ih, add_zero]
      obtain ⟨i,a,ha⟩ := h j.val
      have hn : a ≠ star p _ := by
        intro he
        apply j.property
        rw [← ha, he]
        change X.map (SimplexCategory.σ i).op (star p _) = _
        unfold LinearizeSpec.star
        rw [← ConcreteCategory.comp_apply, ← p.naturality, ConcreteCategory.comp_apply]
        apply congrArg (p.app _)
        apply SSet.stdSimplex.objEquiv.injective
        ext t : 3
        exact @Subsingleton.elim (Fin 1) _ _ _
      let v := (d (op ⦋m⦌)).symm (Finsupp.single ⟨a,hn⟩ b)
      have hv : V.σ i v = (d _).symm (Finsupp.single j b) := by
        apply (d _).injective
        rw [AddEquiv.apply_symm_apply, SimplicialObject.σ, hd]
        simp only [v, AddEquiv.apply_symm_apply, push, Finsupp.liftAddHom_apply_single]
        change symbol B _ (X.σ i a) b = _
        rw [ha, symbol, dite_eq_right j.property]
        rfl
      rw [← hv]
      exact ConcreteCategory.congr_hom (σ_comp_PInfty V i) v
  have hz (z : (C V).X (m+1)) : (objX V (m+1)).arrow z = 0 := by
    rw [← fixed V _ z]
    simpa only [AddEquiv.symm_apply_apply] using! kill (d _ ((objX V (m+1)).arrow z))
  exact ⟨fun a b => (ModuleCat.mono_iff_injective _).mp
    (inferInstance : Mono (objX V (m+1)).arrow) ((hz a).trans (hz b).symm)⟩

/- With zero target for all faces, the whole module is normalized. -/
private lemma full (k : ℕ) [Subsingleton (V.obj (op ⦋k⦌))] :
    Function.Bijective ((objX V (k+1)).arrow) := by
  have h : (objX V (k+1)).Factors (𝟙 (V.obj (op ⦋k+1⦌))) := by
    rw [objX_add_one, Subobject.finset_inf_factors]
    intro i _
    apply kernelSubobject_factors
    ext a
    exact Subsingleton.elim _ _
  refine ⟨(ModuleCat.mono_iff_injective _).mp inferInstance, fun a =>
    ⟨(Subobject.factorThru _ _ h) a, ?_⟩⟩
  exact ConcreteCategory.congr_hom (Subobject.factorThru_arrow _ _ h) a

theorem computation : SphereMooreSpec.computation.{u} := by
  intro k X p x hx _hface hlo hmid hhi B inst V d hd
  let K := C V
  have small (i : ℕ) (hi : i ≠ k+1) : Subsingleton (K.X i) := by
    rcases lt_or_gt_of_ne hi with h | h
    · have := below V i (hlo i h) (d _)
      exact ((ModuleCat.mono_iff_injective (objX V i).arrow).mp inferInstance).subsingleton
    · cases i with
      | zero => omega
      | succ m => exact above V d m (hhi m h) hd
  constructor
  · intro i hi
    have := small i hi
    have := ((ModuleCat.mono_iff_injective (K.iCycles i)).mp inferInstance).subsingleton
    exact ((ModuleCat.epi_iff_surjective (K.homologyπ i)).mp inferInstance).subsingleton
  · have := small k (by omega)
    have := small (k+2) (by omega)
    have hout : K.d (k+1) k = 0 := by
      ext a
      exact Subsingleton.elim _ _
    have hin : K.d (k+2) (k+1) = 0 := by
      ext a
      rw [Subsingleton.elim a 0, map_zero, map_zero]
    have := K.isIso_iCycles (k+1) k (by simp) hout
    have := K.isIso_homologyπ (k+2) (k+1) (by simp) hin
    have := below V k (hlo k (by omega)) (d _)
    let e : K.cycles (k+1) ≃ SumAt B (star p (op ⦋k+1⦌)) :=
      Equiv.ofBijective _ ((d (op ⦋k+1⦌)).bijective.comp
        ((full V k).comp (ConcreteCategory.bijective_of_isIso (K.iCycles (k+1)))))
    refine ⟨fun b => e.symm (symbol B (star p _) x b), fun b => e.apply_symm_apply _, ?_⟩
    exact (ConcreteCategory.bijective_of_isIso (K.homologyπ (k+1))).comp
      (e.symm.bijective.comp (generator hx hmid))

end IndexGeometry.TOP05.SphereMoore
