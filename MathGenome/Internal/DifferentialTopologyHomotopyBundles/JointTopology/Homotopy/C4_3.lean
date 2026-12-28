import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.C4_3
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HAttachBoundary
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HFiberSystem
import Mathlib.Algebra.Category.ModuleCat.Products
import Batteries.Tactic.OpenPrivate

/-! Cell pairs and the cellular differential, paper.tex 8469–8544.

We work with windows of three consecutive integral chain groups. The middle
component of a map determines its action on homology up to the two homotopy
terms. This relation survives tensor and contravariant Hom, without any
flatness or injectivity hypothesis on the coefficients. -/

noncomputable section
open CategoryTheory CategoryTheory.Limits HomologicalComplex Opposite P202.Cellular
open P202Specs.UniversalCoefficientsHomology P202Specs.CohomologyPairs
open P202Specs.RelativeSingularChains
universe u v
namespace JointTopology.Homotopy.C4_3
open HLayer HAttachBoundary Incidence.Splitting HFiberSystem.Spec
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false


variable (M : Type v) [AddCommGroup M]
local instance mapAdd {D : Type*} [Category* D] [Preadditive D] {C : Type*} [Category* C] [Preadditive C] (F : C ⥤ D) [F.Additive] : F.mapShortComplex.Additive :=
  ⟨by intros; apply ShortComplex.hom_ext <;> simp⟩
local instance tensorAdd : (homCoeff.{u,v} M).Additive := by
  unfold homCoeff
  infer_instance

local instance dualAdd : (cohCoeff.{u,v} M).Additive := by
  let : (ShortComplex.opFunctor (ModuleCat.{u} ℤ)).Additive :=
    ⟨fun {_ _ f g} => ShortComplex.hom_ext _ _ rfl rfl rfl⟩
  unfold cohCoeff
  infer_instance


/-! ### Coefficient functors and shift signs -/

/-- The window construction agrees on both objects and morphisms with
homology of the coefficient chain complex. -/
lemma homCoeff_eq (j : ℤ) :
    win.{u} j ⋙ homCoeff M =
    (tensorFunctor ℤ M).mapHomologicalComplex (.down ℤ) ⋙
      HomologicalComplex.homologyFunctor _ _ j := by
  unfold win
  rw [← (ComplexShape.down ℤ).prev_eq' (show (ComplexShape.down ℤ).Rel (j+1) j by simp),
    ← (ComplexShape.down ℤ).next_eq' (show (ComplexShape.down ℤ).Rel j (j-1) by simp)]
  rfl

/-- Evaluation of a cochain on the integral boundary has no extra sign. -/
lemma cohCoeff_eq (j : ℤ) :
    (win.{u} j).op ⋙ cohCoeff M =
    dualComplexFunctor ℤ M (.down ℤ) ⋙ HomologicalComplex.homologyFunctor _ _ j := by
  unfold win
  rw [← (ComplexShape.down ℤ).prev_eq' (show (ComplexShape.down ℤ).Rel (j+1) j by simp),
    ← (ComplexShape.down ℤ).next_eq' (show (ComplexShape.down ℤ).Rel j (j-1) by simp)]
  rfl


section
def Equivalent {S T : Window.{u}} (f g : S ⟶ T) : Prop :=
  ∃ (a : S.X₂ ⟶ T.X₁) (b : S.X₃ ⟶ T.X₂), f.τ₂ - g.τ₂ = a ≫ T.f + S.g ≫ b

lemma Equivalent.eq {S T : Window.{u}} {f g : S ⟶ T} (e : Equivalent f g) :
    ShortComplex.homologyMap f = ShortComplex.homologyMap g := by
  obtain ⟨a,b,h⟩ := e
  apply (cancel_mono T.homologyι).mp
  apply (cancel_epi S.homologyπ).mp
  rw [ShortComplex.π_homologyMap_ι, ShortComplex.π_homologyMap_ι, ← sub_eq_zero,
    ← Preadditive.comp_sub, ← Preadditive.sub_comp, h]
  simp only [Preadditive.add_comp, Preadditive.comp_add, Category.assoc, T.f_pOpcycles,
    comp_zero, S.iCycles_g_assoc, zero_comp, add_zero]

lemma Equivalent.hom {S T : Window.{u}} {f g : S ⟶ T} (e : Equivalent f g) :
    (homCoeff M).map f = (homCoeff M).map g := by
  obtain ⟨a,b,h⟩ := e
  apply Equivalent.eq (f := (tensorFunctor ℤ M).mapShortComplex.map f)
    (g := (tensorFunctor ℤ M).mapShortComplex.map g)
  exact ⟨(tensorFunctor ℤ M).map a, (tensorFunctor ℤ M).map b, by
    have E := congrArg (tensorFunctor ℤ M).map h
    rw [Functor.map_sub,Functor.map_add,Functor.map_comp,Functor.map_comp] at E
    exact E⟩

lemma Equivalent.coh {S T : Window.{u}} {f g : S ⟶ T} (e : Equivalent f g) :
    (cohCoeff M).map f.op = (cohCoeff M).map g.op := by
  obtain ⟨a,b,h⟩ := e
  apply Equivalent.eq (f := (dualFunctor ℤ M).mapShortComplex.map (ShortComplex.opMap f))
    (g := (dualFunctor ℤ M).mapShortComplex.map (ShortComplex.opMap g))
  refine ⟨(dualFunctor ℤ M).map b.op, (dualFunctor ℤ M).map a.op, ?_⟩
  have t := congrArg Quiver.Hom.op h
  rw [op_sub,op_add,op_comp,op_comp,add_comm] at t
  have E := congrArg (dualFunctor ℤ M).map t
  rw [Functor.map_sub,Functor.map_add,Functor.map_comp,Functor.map_comp] at E
  exact E

lemma win_homotopy {A B : Cplx.{u}} {f g : A ⟶ B} (h : Homotopy f g) (j : ℤ) :
    Equivalent ((win j).map f) ((win j).map g) := by
  refine ⟨h.hom j (j+1),h.hom (j-1) j,?_⟩
  have e := h.comm j
  rw [dNext_eq _ (show (ComplexShape.down ℤ).Rel j (j-1) by simp),
    prevD_eq _ (show (ComplexShape.down ℤ).Rel (j+1) j by simp)] at e
  change f.f j - g.f j = h.hom j (j+1) ≫ B.d (j+1) j + A.d j (j-1) ≫ h.hom (j-1) j
  rw [e]
  abel

lemma deg_eq (q : ℤ) (p : ℕ) : deg q p = q + p := by
  induction p with
  | zero => simp [deg]
  | succ p ih => simp [deg,ih,add_assoc]

def signIso {X Y : ModuleCat.{u} ℤ} (p : ℕ) (e : X ≅ Y) : X ≅ Y where
  hom := (-1 : ℤ)^p • e.hom
  inv := (-1 : ℤ)^p • e.inv
  hom_inv_id := by simp [smul_smul,← mul_pow]
  inv_hom_id := by simp [smul_smul,← mul_pow]

def shiftIso (X : TopCat.{u}) (q : ℤ) (p : ℕ) :
    (win q).obj (absC X) ≅ (win (deg q p)).obj (shifted p X) :=
  ShortComplex.isoMk
    (signIso p ((absC X).XIsoOfEq (show q+1 = deg q p + 1 - p by rw [deg_eq]; omega)))
    ((absC X).XIsoOfEq (show q = deg q p - p by rw [deg_eq]; omega))
    (signIso p ((absC X).XIsoOfEq (show q-1 = deg q p - 1 - p by rw [deg_eq]; omega)))
    (by simp [win,shifted,signIso,
      smul_smul,← mul_pow])
    (by simp [win,shifted,signIso])

lemma coeffEquiv {X Y : Cplx.{u}} (j : ℤ) (f : X ⟶ Y)
    (hf : homotopyEquivalences _ _ f) :
    IsIso ((homCoeff M).map ((win j).map f)) ∧
    IsIso ((cohCoeff M).map ((win j).map f).op) := by
  obtain ⟨e,rfl⟩ := hf
  have h := win_homotopy e.homotopyHomInvId j
  have k := win_homotopy e.homotopyInvHomId j
  constructor
  · refine ⟨(homCoeff M).map ((win j).map e.inv), ?_, ?_⟩
    · rw [← Functor.map_comp, ← Functor.map_comp, h.hom M, CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id]
    · rw [← Functor.map_comp, ← Functor.map_comp, k.hom M, CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id]
  · refine ⟨(cohCoeff M).map ((win j).map e.inv).op, ?_, ?_⟩
    · rw [← Functor.map_comp, ← op_comp, ← Functor.map_comp, k.coh M, CategoryTheory.Functor.map_id, op_id, CategoryTheory.Functor.map_id]
    · rw [← Functor.map_comp, ← op_comp, ← Functor.map_comp, h.coh M, CategoryTheory.Functor.map_id, op_id, CategoryTheory.Functor.map_id]
end

/-! ### The connecting map of a degreewise split sequence -/

section
section Extension
variable {U V W Z : Cplx.{u}} (i : U ⟶ V) (π : V ⟶ W)
structure Split : Prop where
  zero : i ≫ π = 0
  inj : ∀ j, Function.Injective (i.f j)
  ker : ∀ j y, π.f j y = 0 → ∃ x, i.f j x = y
  sec : ∀ j, ∃ l : W.X j ⟶ V.X j, l ≫ π.f j = 𝟙 _

variable {i π} (h : Split i π)
include h
lemma Split.lift (j : ℤ) {D : ModuleCat.{u} ℤ} (f : D ⟶ V.X j) (e : f ≫ π.f j = 0) :
    ∃ g : D ⟶ U.X j, g ≫ i.f j = f := by
  let S := ShortComplex.mk (i.f j) (π.f j) (congrArg (fun t => t.f j) h.zero)
  have hs : S.Exact := S.moduleCat_exact_iff.mpr (h.ker j)
  have : Mono S.f := (ModuleCat.mono_iff_injective _).mpr (h.inj j)
  exact ⟨hs.fIsKernel.lift (KernelFork.ofι f e),hs.fIsKernel.fac (KernelFork.ofι f e) WalkingParallelPair.zero⟩


lemma Split.boundary (r : U ⟶ Z) (j : ℤ) :
    ∃ (d : (win (j+1)).obj W ⟶ (win j).obj Z)
      (l : ∀ n, W.X n ⟶ V.X n) (b : W.X (j+1) ⟶ U.X j),
      (∀ n, l n ≫ π.f n = 𝟙 _) ∧
      l (j+1) ≫ V.d (j+1) j - W.d (j+1) j ≫ l j = b ≫ i.f j ∧
      d.τ₂ = b ≫ r.f j := by
  choose l hl using h.sec
  have lift (m n : ℤ) := h.lift n (l m ≫ V.d m n - W.d m n ≫ l n) (by
    rw [Preadditive.sub_comp, Category.assoc, Category.assoc, hl, ← π.comm,
      ← Category.assoc,hl,Category.id_comp,Category.comp_id,sub_self])
  choose b hb using lift
  have anti (m n k : ℤ) : b m n ≫ U.d n k = -(W.d m n ≫ b n k) := by
    have : Mono (i.f k) := (ModuleCat.mono_iff_injective _).mpr (h.inj k)
    apply (cancel_mono (i.f k)).mp
    rw [Category.assoc, ← i.comm, ← Category.assoc, hb, Preadditive.neg_comp,
      Category.assoc, hb, Preadditive.sub_comp, Preadditive.comp_sub,
      Category.assoc, d_comp_d, comp_zero, Category.assoc, ← Category.assoc (W.d m n) (W.d n k),
      d_comp_d, zero_comp, zero_sub, sub_zero]
  have comm (m n k : ℤ) : (b m n ≫ r.f n) ≫ Z.d n k = -(W.d m n ≫ b n k ≫ r.f k) := by
    rw [Category.assoc, r.comm, ← Category.assoc, anti, Preadditive.neg_comp, Category.assoc]
  let t := (W.XIsoOfEq (show j+1-1=j by omega)).hom ≫ (-(b j (j-1) ≫ r.f (j-1)))
  have ht : (b (j+1) j ≫ r.f j) ≫ Z.d j (j-1) = W.d (j+1) (j+1-1) ≫ t := by
    unfold t
    rw [← Category.assoc,d_comp_XIsoOfEq_hom,comm,Preadditive.comp_neg]
  refine ⟨ShortComplex.homMk (-(b (j+1+1) (j+1) ≫ r.f (j+1)))
    (b (j+1) j ≫ r.f j) t ?_ ht,l,b (j+1) j,hl,(hb _ _).symm,rfl⟩
  dsimp only [win,shortComplexFunctor']
  rw [Preadditive.neg_comp,comm,neg_neg]

lemma Split.compare {A : Cplx.{u}} (f : A ⟶ W) (r : U ⟶ Z) (j : ℤ)
    (l : ∀ n, W.X n ⟶ V.X n) (b : W.X (j+1) ⟶ U.X j)
    (hl : ∀ n, l n ≫ π.f n = 𝟙 _)
    (hb : l (j+1) ≫ V.d (j+1) j - W.d (j+1) j ≫ l j = b ≫ i.f j)
    (L : ∀ n, A.X n ⟶ V.X n) (hf : ∀ n, L n ≫ π.f n = f.f n)
    (δ : A.X (j+1) ⟶ U.X j)
    (hδ : L (j+1) ≫ V.d (j+1) j - A.d (j+1) j ≫ L j = δ ≫ i.f j)
    (H : ∀ n, A.X n ⟶ Z.X n) (t : A.X (j+1) ⟶ Z.X j)
    (ht : δ ≫ r.f j - t = H (j+1) ≫ Z.d (j+1) j - A.d (j+1) j ≫ H j) :
    ∃ (a : A.X (j+1) ⟶ Z.X (j+1)) (c : A.X j ⟶ Z.X j),
      f.f (j+1) ≫ b ≫ r.f j - t = a ≫ Z.d (j+1) j + A.d (j+1) j ≫ c := by
  choose x hx using fun n => h.lift n (L n - f.f n ≫ l n) (by
    rw [Preadditive.sub_comp,hf,Category.assoc,hl,Category.comp_id,sub_self])
  have eq : δ - f.f (j+1) ≫ b = x (j+1) ≫ U.d (j+1) j - A.d (j+1) j ≫ x j := by
    have : Mono (i.f j) := (ModuleCat.mono_iff_injective _).mpr (h.inj j)
    apply (cancel_mono (i.f j)).mp
    rw [Preadditive.sub_comp,Preadditive.sub_comp,Category.assoc,← hb,← hδ,
      Category.assoc,← i.comm,← Category.assoc,hx,Category.assoc,hx,
      Preadditive.comp_sub,Preadditive.sub_comp,Preadditive.comp_sub,
      Category.assoc,← Category.assoc (f.f _) (W.d _ _),f.comm,Category.assoc]
    abel
  have e := congrArg (· ≫ r.f j) eq
  simp only [Preadditive.sub_comp, Category.assoc, ← r.comm] at e
  refine ⟨H (j+1) - x (j+1) ≫ r.f (j+1), x j ≫ r.f j - H j, ?_⟩
  rw [show f.f (j+1) ≫ b ≫ r.f j - t = (δ ≫ r.f j - t) - (δ ≫ r.f j - f.f (j+1) ≫ b ≫ r.f j) by abel,ht,e,
    Preadditive.sub_comp,Preadditive.comp_sub,Category.assoc]
  abel
end Extension

variable {E B : Type u} [TopologicalSpace E] [TopologicalSpace B] [CWStructure B]
  (s : C(E,B))

lemma stageSplit (p : ℕ) :
    Split (K.map (inclusionStage s p)) (projection K (layer s (p+1))) := by
  let P := layer s p
  let Q := layer s (p+1)
  let e : P.space ≅ Q.sub :=
    { hom := TopCat.ofHom ⟨fun x => ⟨inclusionStage s p x,x.property⟩,
        (inclusionStage s p).hom.continuous.subtype_mk _⟩
      inv := TopCat.ofHom ⟨fun x => ⟨x.val.val,x.property⟩,
        (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _⟩ }
  change Split (K.map (e.hom ≫ Q.inclusion)) (projection K Q)
  rw [CategoryTheory.Functor.map_comp]
  have iso (j : ℤ) : IsIso ((K.map e.hom).f j) := by
    change IsIso ((K ⋙ eval _ _ j).map e.hom)
    exact ((K ⋙ eval _ _ j).mapIso e).isIso_hom
  constructor
  · rw [Category.assoc]
    change _ ≫ inclusion K Q ≫ projection K Q = _
    simp [projection]
  · intro j
    exact (exactAt Q j).1.comp ((ModuleCat.mono_iff_injective ((K.map e.hom).f j)).mp inferInstance)
  · intro j y hy
    obtain ⟨x,hx⟩ := (exactAt Q j).2.1 y hy
    obtain ⟨z,hz⟩ := (ModuleCat.epi_iff_surjective ((K.map e.hom).f j)).mp inferInstance x
    exact ⟨z,by rw [comp_f,ModuleCat.comp_apply,hz]; exact hx⟩
  · intro j
    have := P202.RelativeCupProduct.ordinary_relative_projective ℤ Q j
    exact Projective.factors (𝟙 ((relC Q).X j)) (proj Q j)
end

/-! ### Identifying every product lift with the same layer comparison -/

section
variable {E B : Type u} [TopologicalSpace E] [TopologicalSpace B] [CWStructure B]
  (s : C(E,B))

abbrev Maps := ∀ p (a : Cell B p), shifted p (fiber s p a) ⟶ relC (layer s p)

def Good (η : ∀ p, Cell B p → Ori p) (f : Maps s) : Prop :=
  ∀ p (a : Cell B p) (L : Lift s a), ProductLift s a (η p a) L →
    ∀ j, L j ≫ proj (layer s p) j = (f p a).f j

lemma maps_exist (η : ∀ p, Cell B p → Ori p) (h : ∀ p a, Fundamental p (η p a)) :
    ∃ f : Maps s, Good s η f ∧ ∀ p, homotopyEquivalences _ _ (Sigma.desc (f p)) := by
  choose g f hg he using fun p => HLayer.comparison s p (η p) (h p)
  refine ⟨fun p a => f p a ≫ relativeMap K (g p a),?_,he⟩
  intro p a L hL j
  obtain ⟨G,hG,hL⟩ := hL
  obtain ⟨hu,hf⟩ := hg p a
  have eq : G = g p a := by
    apply PairMap.ext
    ext x
    exact Subtype.ext ((hG x.1 x.2).trans (hu x.1 x.2).symm)
  subst G
  by_cases hj : j - (p : ℤ) < 0
  · exact (P202.SingularChains.ordinary_negative_chains ℤ ℤ (fiber s p a) _ hj).eq_of_src _ _
  obtain ⟨q,hq⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ j - (p : ℤ))
  obtain rfl : j = ((p+q : ℕ) : ℤ) := by omega
  let n : ℤ := ((p+q : ℕ) : ℤ)
  let e := (absC (fiber s p a)).XIsoOfEq (show (q : ℤ) = n-p by dsimp [n]; omega)
  apply (cancel_epi e.hom).mp
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  obtain ⟨z,rfl⟩ := DiskQuotient.insert_surj (fiber s p a) q x
  simp only [ModuleCat.comp_apply,comp_f]
  erw [hL q z,hf q z]
  exact CategoryTheory.congr_fun (congrArg (fun k => k.f n) (projection_map K (g p a)).symm) _

def chart (q : ℤ) (f : Maps s) : Charts s q := fun p a =>
  (shiftIso (fiber s p a) q p).hom ≫ (win (deg q p)).map (f p a)

lemma shift_move {X Y : TopCat.{u}} (q : ℤ) (p : ℕ) (t : X ⟶ Y) :
    (shiftIso X q (p+1)).hom.τ₂ ≫ shiftedMove p t (deg q p) =
    ((win q).map (K.map t)).τ₂ ≫ (shiftIso Y q p).hom.τ₂ := by
  let j := deg q p
  have h : q = j-p := by unfold j; rw [deg_eq]; omega
  have k : j+1-((p+1 : ℕ) : ℤ) = j-p := by omega
  change ((absC X).XIsoOfEq (h.trans k.symm)).hom ≫ ((absC X).XIsoOfEq k).hom ≫
    (K.map t).f (j-p) = (K.map t).f q ≫ ((absC Y).XIsoOfEq h).hom
  rw [← Category.assoc,XIsoOfEq_hom_comp_XIsoOfEq_hom]
  exact (XIsoOfEq_hom_naturality (K.map t) h).symm

lemma coeff_sum {S T : Window.{u}} (M : Type v) [AddCommGroup M]
    {n : ℕ} (w : Fin n → ℤ) (g : Fin n → (S ⟶ T)) (f : S ⟶ T)
    (h : Equivalent f (∑ i, w i • g i)) :
    (homCoeff M).map f = ∑ i, w i • (homCoeff M).map (g i) ∧
    (cohCoeff M).map f.op = ∑ i, w i • (cohCoeff M).map (g i).op := by
  rw [h.hom M,h.coh M]
  simp only [Functor.map_sum,Functor.map_zsmul,op_sum,op_zsmul,and_self]

lemma middle_sum {S T : Window.{u}} {n : ℕ} (w : Fin n → ℤ) (g : Fin n → (S ⟶ T)) :
    (∑ i, w i • g i).τ₂ = ∑ i, w i • (g i).τ₂ := by
  let a : (S ⟶ T) →+ (S.X₂ ⟶ T.X₂) := ⟨⟨fun k => k.τ₂,rfl⟩,fun _ _ => rfl⟩
  exact (map_sum a _ _).trans (Finset.sum_congr rfl fun i _ => map_zsmul a _ _)

lemma shiftedEquivalent {A Z : Cplx.{u}} {X : TopCat.{u}} (p : ℕ) (q : ℤ)
    (f : shifted (p+1) X ⟶ A)
    (d : (win (deg q p + 1)).obj A ⟶ (win (deg q p)).obj Z)
    {n : ℕ} (w : Fin n → ℤ) (Y : Fin n → TopCat.{u}) (t : ∀ i, X ⟶ Y i)
    (g : ∀ i, shifted p (Y i) ⟶ Z)
    (h : let j := deg q p
         let S := shifted (p+1) X
         ∃ (a : S.X (j+1) ⟶ Z.X (j+1)) (c : S.X j ⟶ Z.X j),
           f.f (j+1) ≫ (show A.X (j+1) ⟶ Z.X j from d.τ₂) - (∑ i, w i • (shiftedMove p (t i) j ≫ (g i).f j)) =
            a ≫ Z.d (j+1) j + S.d (j+1) j ≫ c) :
    Equivalent ((shiftIso X q (p+1)).hom ≫ (win (deg q (p+1))).map f ≫ d)
      (∑ i, w i • ((win q).map (K.map (t i)) ≫ (shiftIso (Y i) q p).hom ≫
        (win (deg q p)).map (g i))) := by
  let j := deg q p
  let S := shifted (p+1) X
  let e := (shiftIso X q (p+1)).hom
  obtain ⟨a,c,h⟩ := h
  let l := (S.XIsoOfEq (show j+1-1=j by omega)).hom
  have el : e.τ₂ ≫ S.d (j+1) j = ((win q).obj (absC X)).g ≫ e.τ₃ ≫ l := by
    have he := congrArg (· ≫ l) e.comm₂₃
    change (e.τ₂ ≫ S.d (j+1) (j+1-1)) ≫ l = _ at he
    unfold l at *
    rw [Category.assoc,d_comp_XIsoOfEq_hom,Category.assoc] at he
    exact he
  refine ⟨e.τ₂ ≫ a,e.τ₃ ≫ l ≫ c,?_⟩
  rw [middle_sum]
  simp only [ShortComplex.comp_τ₂, ← Category.assoc _ (shiftIso _ _ _).hom.τ₂,
    ← shift_move,Category.assoc]
  have u := congrArg (e.τ₂ ≫ ·) h
  erw [Preadditive.comp_sub,Preadditive.comp_sum,Preadditive.comp_add,
    ← Category.assoc _ ((shifted (p+1) X).d _ _),el] at u
  simp only [Preadditive.comp_zsmul,Category.assoc] at u
  exact u
end

/-! ### Signed incidence in the two variances -/

section
variable {E B : Type u} [TopologicalSpace E] [TopologicalSpace B] [CWStructure B]
  (s : C(E,B))

lemma differentials (η : ∀ p, Cell B p → Ori p) (h : ∀ p a, Fundamental p (η p a))
    (T : Moves s) (hT : Correct s T) (q : ℤ) (f : Maps s) (hf : Good s η f) :
    ∃ d : ∀ p, row s q (p+1) ⟶ row s q p, (∀ p, Triple s q p (d p)) ∧
    ∀ p (a : Cell B (p+1)), ∃ (n : ℕ) (N : Normalization a n) (w : Fin n → ℤ),
      Signs N (η _ a) (η p) w ∧ Lifts N ∧
      ∀ (M : Type v) [AddCommGroup M], Formula M s q (chart s q f) d T N w := by
  choose d l b hl hb hd using fun p => (stageSplit s p).boundary
    (projection K (layer s p)) (deg q p)
  refine ⟨d,fun p => ⟨l p _,l p _,b p,hl p _,hl p _,hb p,hd p⟩,?_⟩
  intro p a
  obtain ⟨n,N,w,sg,lift,comp⟩ := attachBoundary p a (η _ a) (η p) (h _ a) (h p)
  refine ⟨n,N,w,sg,lift,?_⟩
  obtain ⟨L,R,U,δ,H,hL,hR,hU,eq⟩ := comp s
  have hu : U = fun i => TopCat.ofHom (T (route N i)) := by
    funext i
    apply TopCat.hom_ext
    ext x : 1
    exact (hU i x).trans (hT _ x).symm
  subst U
  let j := deg q p
  have hj := (eq j).2
  simp_rw [fun i => hf p (N.c i) (R (N.c i)) (hR _) j] at hj
  have hc := (stageSplit s p).compare (f (p+1) a) (projection K (layer s p)) j
    (l p) (b p) (hl p) (hb p) L (hf _ a L hL) (δ j) (eq j).1 H _ hj
  have he := shiftedEquivalent (X := fiber s (p+1) a) p q (f _ a) (d p) w
    (fun i => fiber s p (N.c i)) (fun i => TopCat.ofHom (T (route N i)))
    (fun i => f p (N.c i)) (by dsimp only; rw [hd]; exact hc)
  intro M _
  have hh := coeff_sum M w _ _ he
  unfold Formula chart
  simp only [Functor.map_comp,op_comp,Category.assoc] at hh ⊢
  exact hh
end

/-! ### Cohomology of the coproduct -/

section
open private productClasses from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Common.Homology
variable {I : Type u} (M : Type v) [AddCommGroup M]

lemma degreeUniversal (R : Type) [CommRing R] [Module R M] (F : I → ChainComplex (ModuleCat.{u} R) ℤ) (j : ℤ) :
    Function.Bijective (fun x : (∐ F).X j →ₗ[R] M =>
      fun i => x.comp ((Sigma.ι F i).f j).hom) := by
  classical
  let G := eval (ModuleCat.{u} R) (.down ℤ) j
  let A := fun i => G.obj (F i)
  let e := (ModuleCat.coprodIsoDirectSum.{0,u,u} A).symm ≪≫ asIso (sigmaComparison G F)
  have he (i : I) (x : (F i).X j) :
      e.hom (DirectSum.lof R I (fun i => A i) i x) = (Sigma.ι F i).f j x := by
    have h := ModuleCat.lof_coprodIsoDirectSum_inv.{0,u,u} A i
    exact CategoryTheory.congr_fun (show _ ≫ e.hom = G.map (Sigma.ι F i) from
      (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ sigmaComparison G F) h).trans
        (ι_comp_sigmaComparison G F i))) x
  constructor
  · intro x y h
    have k : x.comp e.hom.hom = y.comp e.hom.hom := by
      apply DirectSum.linearMap_ext _; intro i
      apply LinearMap.ext; intro z
      change x (e.hom (DirectSum.lof R I (fun i => A i) i z)) = y (e.hom _)
      rw [he]
      exact LinearMap.congr_fun (congrFun h i) z
    apply LinearMap.ext
    intro z
    obtain ⟨v,rfl⟩ := (ModuleCat.epi_iff_surjective e.hom).mp inferInstance z
    exact LinearMap.congr_fun k v
  · intro y
    let d := DirectSum.toModule R I M y
    refine ⟨d.comp e.inv.hom,?_⟩
    funext i
    apply LinearMap.ext
    intro z
    change d (e.inv ((Sigma.ι F i).f j z)) = y i z
    rw [← he,← ModuleCat.comp_apply,e.hom_inv_id,ModuleCat.id_apply]
    exact DirectSum.toModule_lof _ _ _

lemma piIso {R : Type} [CommRing R] {X : ModuleCat.{max u v} R} {Y : I → ModuleCat.{max u v} R}
    (g : ∀ i, X ⟶ Y i) (h : Function.Bijective fun x : X => fun i => g i x) :
    IsIso (Pi.lift g) := by
  let e := ModuleCat.piIsoPi.{0,u,v} Y
  have he : Function.Bijective (Pi.lift g ≫ e.hom) := by
    have t : (fun x : X => fun i => g i x) = ⇑(Pi.lift g ≫ e.hom) := by
      funext x i
      exact CategoryTheory.congr_fun (show g i = (Pi.lift g ≫ e.hom) ≫
        ModuleCat.ofHom (LinearMap.proj i : (∀ i, Y i) →ₗ[R] Y i) by
        rw [Category.assoc, ModuleCat.piIsoPi_hom_ker_subtype]; simp []) x
    exact t ▸ h
  have : Mono (Pi.lift g ≫ e.hom) := (ModuleCat.mono_iff_injective _).mpr he.1
  have : Epi (Pi.lift g ≫ e.hom) := (ModuleCat.epi_iff_surjective _).mpr he.2
  have := isIso_of_mono_of_epi (Pi.lift g ≫ e.hom)
  exact IsIso.of_isIso_comp_right (Pi.lift g) e.hom

lemma dualSum (F : I → Cplx.{u}) (j : ℤ) :
    IsIso (Pi.lift fun i => (cohCoeff M).map ((win j).map (Sigma.ι F i)).op) := by
  let D := dualComplexFunctor ℤ M (.down ℤ)
  have h := productClasses (D.obj (op (∐ F))) (fun i => D.obj (op (F i)))
    (fun i => D.map (Sigma.ι F i).op) (degreeUniversal M ℤ F) j
  unfold win
  rw [← (ComplexShape.down ℤ).prev_eq' (show (ComplexShape.down ℤ).Rel (j+1) j by simp),
    ← (ComplexShape.down ℤ).next_eq' (show (ComplexShape.down ℤ).Rel j (j-1) by simp)]
  apply piIso
  exact h
end

/-! ### Finite support on tensor homology -/

section
open Filter
variable {I : Type u}

lemma sumInduction {R : Type} [CommRing R] (A : I → ModuleCat.{max u v} R)
    (P : (∐ A : ModuleCat R) → Prop)
    (hz : P 0) (ha : ∀ x y, P x → P y → P (x+y))
    (hs : ∀ i x, P (Sigma.ι A i x)) (x : (∐ A : ModuleCat R)) : P x := by
  classical
  let e := ModuleCat.coprodIsoDirectSum.{0,u,v} A
  obtain ⟨z,rfl⟩ := (ModuleCat.epi_iff_surjective e.inv).mp inferInstance x
  induction z using DirectSum.induction_on with
  | zero => rwa [map_zero]
  | add _ _ hx hy => rw [map_add]; exact ha _ _ hx hy
  | of i x =>
    have t := CategoryTheory.congr_fun (ModuleCat.lof_coprodIsoDirectSum_inv.{0,u,v} A i) x
    exact (show P (e.inv (DirectSum.lof R I (fun i => A i) i x)) from
      (show e.inv (DirectSum.lof R I (fun i => A i) i x) = Sigma.ι A i x from t).symm ▸ hs i x)

lemma fixed_sum {R : Type} [CommRing R] (A : I → ModuleCat.{max u v} R)
    (e : Finset I → ((∐ A) ⟶ ∐ A))
    (h : ∀ (s : Finset I) i, i ∈ s → Sigma.ι A i ≫ e s = Sigma.ι A i) (x : (∐ A : ModuleCat R)) :
    ∀ᶠ s in atTop, e s x = x := by
  induction x using sumInduction A with
  | hz => exact Eventually.of_forall (fun _ => map_zero _)
  | ha x y hx hy =>
    filter_upwards [hx,hy] with s h1 h2
    rw [map_add,h1,h2]
  | hs i x =>
    filter_upwards [eventually_ge_atTop ({i} : Finset I)] with s hs
    exact CategoryTheory.congr_fun (h s i (hs (Finset.mem_singleton_self _))) x

variable [DecidableEq I] (F : I → Cplx.{u})
def retractCell (i : I) : ∐ F ⟶ F i :=
  Sigma.desc fun k => if h : k = i then eqToHom (congrArg F h) else 0

def truncateSum (s : Finset I) : ∐ F ⟶ ∐ F :=
  ∑ i ∈ s, retractCell F i ≫ Sigma.ι F i

lemma truncate_ι (s : Finset I) (i : I) (hi : i ∈ s) :
    Sigma.ι F i ≫ truncateSum F s = Sigma.ι F i := by
  unfold truncateSum retractCell
  rw [Preadditive.comp_sum,Finset.sum_eq_single_of_mem i hi]
  · simp
  · intro k _ h
    simp [Ne.symm h]

lemma degree_fixed (j : ℤ) (x : (∐ F).X j) :
    ∀ᶠ s in atTop, (truncateSum F s).f j x = x := by
  let G := eval (ModuleCat.{u} ℤ) (.down ℤ) j
  let A := fun i => G.obj (F i)
  let e := asIso (sigmaComparison G F)
  obtain ⟨y,rfl⟩ := (ModuleCat.epi_iff_surjective e.hom).mp inferInstance x
  have t := fixed_sum.{u,u} A (fun s => e.hom ≫ G.map (truncateSum F s) ≫ e.inv)
    (by
      intro s i hi
      change Sigma.ι _ _ ≫ sigmaComparison G F ≫ _ ≫ inv (sigmaComparison G F) = _
      rw [ι_comp_sigmaComparison_assoc,← Category.assoc,← Functor.map_comp,truncate_ι _ _ _ hi,
        map_ι_comp_inv_sigmaComparison]) y
  filter_upwards [t] with s hs
  have h := congrArg (fun z => e.hom z) hs
  dsimp only [ModuleCat.comp_apply] at h
  rw [← ModuleCat.comp_apply,Category.assoc,Category.assoc,e.inv_hom_id,Category.comp_id] at h
  exact h

variable (M : Type v) [AddCommGroup M]
lemma tensor_fixed (j : ℤ) (x : (tensorFunctor ℤ M).obj ((∐ F).X j)) :
    ∀ᶠ s in atTop, (tensorFunctor ℤ M).map ((truncateSum F s).f j) x = x := by
  change TensorProduct ℤ ((∐ F).X j) M at x
  induction x using TensorProduct.inductionOn with
  | add x y hx hy =>
    filter_upwards [hx,hy] with s h1 h2
    rw [map_add,h1,h2]
  | tmul x y =>
    filter_upwards [degree_fixed F j x] with s h
    exact congrArg (fun z => TensorProduct.tmul ℤ z y) h

lemma classes_fixed (j : ℤ) (x : (homCoeff M).obj ((win j).obj (∐ F))) :
    ∀ᶠ s in atTop, (homCoeff M).map ((win j).map (truncateSum F s)) x = x := by
  let S := (tensorFunctor ℤ M).mapShortComplex.obj ((win j).obj (∐ F))
  obtain ⟨z,rfl⟩ := (ModuleCat.epi_iff_surjective S.homologyπ).mp inferInstance x
  filter_upwards [tensor_fixed F M j (S.iCycles z)] with s hs
  let f : S ⟶ S := (tensorFunctor ℤ M).mapShortComplex.map ((win j).map (truncateSum F s))
  have hz : ShortComplex.cyclesMap f z = z := by
    apply (ModuleCat.mono_iff_injective S.iCycles).mp inferInstance
    rw [← ModuleCat.comp_apply,ShortComplex.cyclesMap_i,ModuleCat.comp_apply]
    exact hs
  change ShortComplex.homologyMap f (S.homologyπ z) = _
  rw [← ModuleCat.comp_apply,ShortComplex.homologyπ_naturality,ModuleCat.comp_apply,hz]

lemma sumCriterion (G : Cplx.{u} ⥤ ModuleCat.{max u v} ℤ) [G.Additive]
    (h : ∀ x : G.obj (∐ F), ∀ᶠ s in atTop, G.map (truncateSum F s) x = x) :
    IsIso (sigmaComparison G F) := by
  let A := fun i => G.obj (F i)
  let r := fun s : Finset I => ∑ i ∈ s, G.map (retractCell F i) ≫ Sigma.ι A i
  have hr (s : Finset I) : r s ≫ sigmaComparison G F = G.map (truncateSum F s) := by
    simp only [A,r,truncateSum,Functor.map_sum,Functor.map_comp,Preadditive.sum_comp,
      Category.assoc,ι_comp_sigmaComparison]
  have hl (s : Finset I) (i : I) (hi : i ∈ s) :
      Sigma.ι A i ≫ sigmaComparison G F ≫ r s = Sigma.ι A i := by
    rw [ι_comp_sigmaComparison_assoc]
    unfold r
    rw [Preadditive.comp_sum,Finset.sum_eq_single_of_mem i hi]
    · rw [← Category.assoc,← Functor.map_comp]
      simp [retractCell,A]
    · intro k _ hki
      rw [← Category.assoc,← Functor.map_comp]
      simp [retractCell,Ne.symm hki]
  have : Mono (sigmaComparison G F) := by
    apply (ModuleCat.mono_iff_injective _).mpr
    intro x y hxy
    have z := fixed_sum.{u,v} A (fun s => sigmaComparison G F ≫ r s) hl
    obtain ⟨s,hx,hy⟩ := ((z x).and (z y)).exists
    exact hx.symm.trans ((congrArg (fun t => r s t) hxy).trans hy)
  have : Epi (sigmaComparison G F) := by
    apply (ModuleCat.epi_iff_surjective _).mpr
    intro x
    obtain ⟨s,hs⟩ := (h x).exists
    exact ⟨r s x, by rw [← ModuleCat.comp_apply,hr,hs]⟩
  exact isIso_of_mono_of_epi _

lemma tensorSum (j : ℤ) :
    IsIso (Sigma.desc fun i => (homCoeff M).map ((win j).map (Sigma.ι F i))) := by
  let : (win.{u} j).Additive := ⟨fun {_ _ _ _} => ShortComplex.hom_ext _ _ rfl rfl rfl⟩
  exact sumCriterion F (win j ⋙ homCoeff M) (classes_fixed F M j)
end

/-! ### Assembly of the cellular coordinates -/

section
variable {I : Type u} {X Y : I → ModuleCat.{max u v} ℤ} {U V : ModuleCat.{max u v} ℤ}

lemma assembleSum (e : ∀ i, X i ⟶ Y i) (f : ∀ i, Y i ⟶ U) (g : U ⟶ V)
    [∀ i, IsIso (e i)] (hf : IsIso (Sigma.desc f)) (hg : IsIso g)
    (k : ∀ i, X i ⟶ V) (hk : ∀ i, k i = e i ≫ f i ≫ g) :
    IsIso (Sigma.desc k) := by
  have eq : Sigma.desc k = Limits.Sigma.map e ≫ Sigma.desc f ≫ g := by
    apply Sigma.hom_ext
    intro i
    rw [Sigma.ι_comp_desc,Sigma.ι_map_assoc,Sigma.ι_comp_desc_assoc,hk]
  rw [eq]
  infer_instance

lemma assemblePi (e : ∀ i, Y i ⟶ X i) (f : ∀ i, U ⟶ Y i) (g : V ⟶ U)
    [∀ i, IsIso (e i)] (hf : IsIso (Pi.lift f)) (hg : IsIso g)
    (k : ∀ i, V ⟶ X i) (hk : ∀ i, k i = g ≫ f i ≫ e i) :
    IsIso (Pi.lift k) := by
  have eq : Pi.lift k = g ≫ Pi.lift f ≫ Limits.Pi.map e := by
    apply Pi.hom_ext
    intro i
    simp [hk]
  rw [eq]
  infer_instance

lemma assemble (M : Type v) [AddCommGroup M] (j : ℤ) (A : I → Window.{u})
    (F : I → Cplx.{u}) (B : Cplx.{u}) (e : ∀ i, A i ≅ (win j).obj (F i))
    (f : ∀ i, F i ⟶ B) (hf : homotopyEquivalences _ _ (Sigma.desc f)) :
    IsIso (Sigma.desc fun i => (homCoeff M).map ((e i).hom ≫ (win j).map (f i))) ∧
    IsIso (Pi.lift fun i => (cohCoeff M).map ((e i).hom ≫ (win j).map (f i)).op) := by
  classical
  obtain ⟨hh,hc⟩ := coeffEquiv M j _ hf
  constructor
  · refine assembleSum (fun i => (homCoeff M).map (e i).hom) _ _ (tensorSum F M j) hh _ ?_
    intro i
    rw [← Sigma.ι_comp_desc f i]; simp only [Functor.map_comp]
  · refine assemblePi (fun i => (cohCoeff M).map (e i).hom.op) _ _ (dualSum M F j) hc _ ?_
    intro i
    rw [← Sigma.ι_comp_desc f i]; simp only [Functor.map_comp,op_comp,Category.assoc]

theorem cellPairs : result.{u,v} := by
  intro E B _ _ _ s η h
  obtain ⟨T,hT,_⟩ := HFiberSystem.systems.{u,v} s
  obtain ⟨f,hf,he⟩ := maps_exist s η h
  refine ⟨T,hT,?_⟩
  intro q
  obtain ⟨d,hd,formula⟩ := differentials.{u,v} s η h T hT q f hf
  refine ⟨chart s q f,d,hd,?_,formula⟩
  intro M _ p
  exact assemble M (deg q p) (entry s q p) (fun a => shifted p (fiber s p a))
    (relC (layer s p)) (fun a => shiftIso (fiber s p a) q p) (f p) (he p)
end

end JointTopology.Homotopy.C4_3
