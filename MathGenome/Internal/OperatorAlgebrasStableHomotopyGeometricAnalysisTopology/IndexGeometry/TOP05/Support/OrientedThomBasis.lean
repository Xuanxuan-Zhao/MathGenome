import Mathlib.CategoryTheory.Monoidal.CoherenceLemmas
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_Telescope
import Mathlib.Algebra.DirectSum.Finsupp
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.OrientedThomBasis
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.ThomHomology
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.OrientedCapLayers
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.OrientedThomWords
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.OrientedThomContinuity
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.OrientedThomFiltration
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.OrientedThomRealization
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.Telescope
import Mathlib.LinearAlgebra.TensorProduct.Basis

noncomputable section
open CategoryTheory MonoidalCategory HomotopicalAlgebra JointGeometry.Spectra.Specs
open scoped DirectSum Classical
namespace IndexGeometry.TOP05.OrientedThomBasis
open ThomSpectra OrientedBasisSpec ThomHomologySpec OrientedCapLayersSpec OrientedThomWordsSpec
open OrientedThomRealizationSpec (level block Source act)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option linter.unusedSectionVars false

section
variable [ModelCategory C] [MonoidalCategory C] [SymmetricCategory C]
  [(cofibrantObjects C).IsMonoidal] [MonoidalCategory H] [SymmetricCategory H]
  [D.Braided] {B : Presentation} {G : Grading} {W : MU B}
  {T : Charts B G W} (S : StageSystem T) {E : H} (r : MonObj E)
  (b : ∀ i, OrientedBasisSpec.pi G (E ⊗ X T) (d i))

def product {Y Z V : H} {i j n : ℤ} (h : n = i + j)
    (u : G.S i ⟶ E ⊗ Y) (v : G.S j ⟶ E ⊗ Z) (m : Y ⊗ Z ⟶ V) :
    G.S n ⟶ E ⊗ V :=
  eqToHom (congrArg G.S h) ≫ (G.add i j).hom ≫ (u ⊗ₘ v) ≫
    tensorμ E Y E Z ≫ (r.mul ⊗ₘ m)

lemma product_map {Y Z V Y' Z' V' : H} {i j n : ℤ} (h : n = i + j)
    (u : G.S i ⟶ E ⊗ Y) (v : G.S j ⟶ E ⊗ Z) (m : Y ⊗ Z ⟶ V)
    (f : Y ⟶ Y') (g : Z ⟶ Z') (l : V ⟶ V') (m' : Y' ⊗ Z' ⟶ V')
    (hm : (f ⊗ₘ g) ≫ m' = m ≫ l) :
    product (G := G) r h u v m ≫ E ◁ l =
      product (G := G) r h (u ≫ E ◁ f) (v ≫ E ◁ g) m' := by
  simp only [product, Category.assoc, ← id_tensorHom, ← tensorHom_comp_tensorHom]
  rw [tensorμ_natural_assoc, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom,
    hm]
  simp

def fromStage (j : ℕ)
    (v : G.S (d (j+2)) ⟶ E ⊗ Q.obj (S.U (j+2)).F.obj) :
    G.S (d (j+1)) ⟶ E ⊗ level W 1 :=
  eqToHom (congrArg G.S (show d (j+1) = d (j+2) + -2 by unfold d; omega)) ≫
    (G.add _ _).hom ≫ v ▷ G.S (-2) ≫ (α_ _ _ _).hom ≫
      E ◁ (Q.map (S.u (j+2)) ▷ G.S (-2) ≫ reduce T)

lemma fromStage_map (j : ℕ)
    (v : G.S (d (j+2)) ⟶ E ⊗ Q.obj (S.U (j+2)).F.obj)
    (hv : v ≫ E ◁ Q.map (S.u (j+2)) = G.rep _ _ (b (j+2))) :
    fromStage S j v ≫ E ◁ W.a 1 =
      G.rep _ _ (lower T (reduce T ≫ W.a 1) (j+1) (b (j+2))) := by
  unfold lower fromStage
  rw [Equiv.apply_symm_apply, ← hv]
  simp only [comp_whiskerRight, Category.assoc, MonoidalCategory.whiskerLeft_comp,
    whisker_assoc, X, Iso.inv_hom_id_assoc]

/-- A word represented before stabilization, with each positive factor coming
from the indicated finite projective stage. -/
inductive Lift : Exp → (k : ℕ) → (n : ℤ) → (G.S n ⟶ E ⊗ level W k) → Prop
  | unit (u : 𝟙_ C ⟶ (W.g 0).F.obj)
      (hu : u = W.unital.choose)
      (h : degree 0 = 0) :
      Lift 0 0 (degree 0)
        (eqToHom (congrArg G.S h) ≫ G.zero.hom ≫ (λ_ (𝟙_ H)).inv ≫
          (r.one ⊗ₘ (Functor.LaxMonoidal.ε D ≫ Q.map u)))
  | gen (j : ℕ) (v : G.S (d (j+2)) ⟶ E ⊗ Q.obj (S.U (j+2)).F.obj)
      (hv : v ≫ E ◁ Q.map (S.u (j+2)) = G.rep _ _ (b (j+2))) :
      Lift (Finsupp.single j 1) 1 (d (j+1)) (fromStage S j v)
  | mul {a c : Exp} {k l : ℕ} {i j n : ℤ}
      {u : G.S i ⟶ E ⊗ level W k} {v : G.S j ⟶ E ⊗ level W l}
      (hu : Lift a k i u) (hv : Lift c l j v) (h : n = i+j)
      : Lift (a+c) (k+l) n (product (G := G) r h u v (block W k l))

variable (z : ∀ a, OrientedBasisSpec.pi G (E ⊗ W.M) (degree a))

def Realized (a : Exp) : Prop :=
  ∃ u : G.S (degree a) ⟶ E ⊗ level W (length a),
    Lift S r b a (length a) (degree a) u ∧
    u ≫ E ◁ W.a (length a) = G.rep _ _ (z a)

lemma realized_of_heq {a : Exp} {k : ℕ} {n : ℤ} {u : G.S n ⟶ E ⊗ level W k}
    (h : Lift S r b a k n u) (hk : length a = k) (hn : degree a = n)
    (y : OrientedBasisSpec.pi G (E ⊗ W.M) n) (hy : HEq (z a) y)
    (hu : u ≫ E ◁ W.a k = G.rep _ _ y) : Realized S r b z a := by
  subst k n
  exact ⟨u,h,hu.trans (congrArg (G.rep _ _) (eq_of_heq hy).symm)⟩

theorem finiteWords (hb : Supported S b)
    (hz : Words (G := G) r W (fun j => lower T (reduce T ≫ W.a 1) (j+1) (b (j+2))) z)
    (a : Exp) : Realized S r b z a := by
  have zero : Realized S r b z 0 := by
    have hu := W.unital.choose_spec.2
    refine realized_of_heq S r b z (Lift.unit W.unital.choose rfl (by simp [degree,d,weight]))
      (by simp [length]) rfl _ HEq.rfl ?_
    rw [hz.1]
    conv_rhs => rw [hu]
    simp only [Category.assoc, ← id_tensorHom, tensorHom_comp_tensorHom, Category.comp_id]
  have add (a c : Exp) (ha : Realized S r b z a) (hc : Realized S r b z c) :
      Realized S r b z (a+c) := by
    obtain ⟨u,hu,eu⟩ := ha
    obtain ⟨v,hv,ev⟩ := hc
    obtain ⟨h,eq⟩ := hz.2.2 a c
    refine realized_of_heq S r b z (Lift.mul hu hv h)
      (Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)) rfl _ HEq.rfl ?_
    have hm : (W.a (length a) ⊗ₘ W.a (length c)) ≫ W.m.mul =
        block W (length a) (length c) ≫ W.a (length a + length c) := by
      unfold block
      rw [Category.assoc]
      exact (W.mult _ _).choose_spec.2
    rw [product_map (G := G) r h u v _ _ _ _ _ hm, eu, ev]
    exact eq.symm
  have one (j : ℕ) : Realized S r b z (Finsupp.single j 1) := by
    obtain ⟨y,hy⟩ := hb (j+2)
    have hv : G.rep _ _ y ≫ E ◁ Q.map (S.u (j+2)) = G.rep _ _ (b (j+2)) := by
      rw [← G.natural]
      exact congrArg (G.rep _ _) hy
    exact realized_of_heq S r b z (Lift.gen j _ hv) (by simp [length])
      (by simp [degree,weight]) _ (hz.2.1 j) (fromStage_map S b j _ hv)
  induction a using Finsupp.induction_linear with
  | zero => exact zero
  | add a c ha hc => exact add a c ha hc
  | single j n =>
    induction n with
    | zero => simpa using zero
    | succ n ih =>
      rw [Finsupp.single_add]
      exact add _ _ ih (one j)

end

open P202.Cellular P202Specs.CellularChains P202Specs.SingularChains
  P202Specs.RelativeSingularChains HomologicalComplex

section Matrices
open scoped TensorProduct

def matrix {I V : Type} [AddCommGroup V] [Module ℤ V]
    {k : ℕ} (e : (I →₀ ℤ) ≃ₗ[ℤ] V) (σ : I ≃ Word k)
    (A : Type) [AddCommGroup A] [Module ℤ A] :
    (Word k →₀ A) ≃+ V ⊗[ℤ] A :=
  let t := (TensorProduct.equivFinsuppOfBasisLeft (N := A)
    ((Module.Basis.ofRepr e.symm).reindex σ)).symm
  ⟨t.toEquiv,fun x y => map_add t x y⟩

lemma matrix_single {I V : Type} [AddCommGroup V] [Module ℤ V]
    {k : ℕ} (e : (I →₀ ℤ) ≃ₗ[ℤ] V) (σ : I ≃ Word k)
    (A : Type) [AddCommGroup A] [Module ℤ A] (a : Word k) (x : A) :
    matrix e σ A (Finsupp.single a x) = e (Finsupp.single (σ.symm a) 1) ⊗ₜ[ℤ] x := by
  unfold matrix
  let b := (Module.Basis.ofRepr e.symm).reindex σ
  change (TensorProduct.equivFinsuppOfBasisLeft (N := A) b).symm (Finsupp.single a x) = _
  rw [TensorProduct.equivFinsuppOfBasisLeft_symm_apply,Finsupp.sum_single_index (by simp)]
  unfold b
  rw [Module.Basis.reindex_apply]
  rfl

/-- Above the stable rank bound the same cellular coordinates work for every
coefficient group, including torsion groups. -/
def StableLayers (A : ThomLevels.Utower) (b : Tables A) (r : ℕ) (hr : 0 < r) : Prop :=
  ∃ w : CWStructure (A.level r), letI := w
    (∀ i, IsEmpty (Cell (A.level r) (2*i+1))) ∧
    ∀ k, ∀ hk : k ≤ r, let n := deg r k
         let X := ↥(A.level r)
         let j : skeletalSpace X (n+1) ⟶ T A r := TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩
         let p := homologyMap (projection (ordinaryFunctor ℤ ℤ) (skeletalPair X n)) (n : ℤ)
         ∃ lift : Word k → HZ (skeletalSpace X (n+1)) n,
           (∀ a, (homologyFunctor ℤ ℤ (n : ℤ)).map j (lift a) =
             b r k hr ((ThomHomology.forgetLength hk).symm a)) ∧
           ∀ (V : Type) [AddCommGroup V],
             ∃ u : (Word k →₀ V) ≃+ chainGroup X ℤ ℤ n ⊗[ℤ] V,
               ∀ a v, u (Finsupp.single a v) = p (lift a) ⊗ₜ[ℤ] v

theorem stableLayers {A : ThomLevels.Utower} {b : Tables A} {r : ℕ} {hr : 0 < r}
    (h : layers A r hr b) : StableLayers A b r hr := by
  obtain ⟨w,odd,hw⟩ := h
  refine ⟨w,odd,fun k hk => ?_⟩
  obtain ⟨l,hl,e,he⟩ := hw k
  let σ := ThomHomology.forgetLength hk
  refine ⟨fun a => l (σ.symm a),fun a => hl _,fun V _ => ⟨matrix e σ V,fun a v => ?_⟩⟩
  rw [matrix_single,he]

end Matrices

section
variable [ModelCategory C] [MonoidalCategory C] [SymmetricCategory C]
  [(cofibrantObjects C).IsMonoidal] [MonoidalCategory H] [SymmetricCategory H]
  [D.Braided] {B : Presentation} (W : MU B)

theorem integralData :
    ∃ x b, Positive x ∧ generators W.A W.R W.coord x b ∧ blocks W.A W.R b ∧
      (∀ r hr, StableLayers W.A b r hr) ∧
      ∃ e g, fiberClass W.A W.R W.coord b e g ∧ presentation W.A W.R b W.maps e g := by
  obtain ⟨_,_,x,hx,h⟩ := ThomHomology.calculation
  obtain ⟨b,hg,hb,hl⟩ := h W.A W.R W.red W.blocks W.cmp W.swap W.coord
  exact ⟨x,b,hx,hg,hb,fun r hr => stableLayers ((hl r hr).2.2 hr),
    ThomHomology.spectrum W.A W.R W.red W.blocks W.cmp W.swap W.coord x b hx hg hb W.maps W.stage⟩
end

section Union
variable {A : ℕ → Type} [∀ k, AddCommGroup (A k)]
  {Y : Type} [AddCommGroup Y]

/-- Assembly by increasing weight. No bounds on the groups in a fixed
total degree are required. -/
theorem assembleWeights (F : ℕ → AddSubgroup Y) (mono : Monotone F)
    (empty : F 0 = ⊥) (exhaust : ∀ y, ∃ k, y ∈ F k)
    (u : ∀ k, A k →+ Y)
    (supported : ∀ k x, u k x ∈ F (k+1))
    (indep : ∀ k x, u k x ∈ F k → x = 0)
    (spans : ∀ k y, y ∈ F (k+1) → ∃ x, y - u k x ∈ F k) :
    Function.Bijective (DirectSum.toAddMonoid u) := by
  let f := DirectSum.toAddMonoid u
  have image (k : ℕ) (a : ⨁ i, A i) (ha : ∀ i ∈ a.support, i < k) : f a ∈ F k := by
    rw [← DirectSum.sum_support_of a, map_sum]
    apply AddSubgroup.sum_mem
    intro i hi
    simp only [f,DirectSum.toAddMonoid_of]
    exact mono (ha i hi) (supported i _)
  constructor
  · apply (injective_iff_map_eq_zero f).mpr
    intro a h
    by_contra hn
    have ne : a.support.Nonempty := by
      by_contra he
      apply hn
      exact DirectSum.ext fun i => by
        by_contra hi
        exact he ⟨i,DFinsupp.mem_support_iff.mpr hi⟩
    let k := a.support.max' ne
    have hk : k ∈ a.support := Finset.max'_mem _ _
    have low : ∀ i ∈ (a - DirectSum.of A k (a k)).support, i < k := by
      intro i hi
      have hi' := DFinsupp.mem_support_iff.mp hi
      rw [DirectSum.sub_apply] at hi'
      by_cases e : i = k
      · subst i
        simp at hi'
      rw [DirectSum.of_eq_of_ne _ _ _ e, sub_zero] at hi'
      exact lt_of_le_of_ne (Finset.le_max' _ _ (DFinsupp.mem_support_iff.mpr hi')) e
    have mem := image k _ low
    rw [map_sub,h,zero_sub] at mem
    apply DFinsupp.mem_support_iff.mp hk
    apply indep k
    simpa [f] using (F k).neg_mem_iff.mp mem
  · intro y
    obtain ⟨k,hk⟩ := exhaust y
    induction k generalizing y with
    | zero =>
      rw [empty,AddSubgroup.mem_bot] at hk
      exact ⟨0,(map_zero _).trans hk.symm⟩
    | succ k ih =>
      obtain ⟨x,hx⟩ := spans k y hk
      obtain ⟨a,ha⟩ := ih _ hx
      exact ⟨a + DirectSum.of A k x, by rw [map_add,ha,DirectSum.toAddMonoid_of,sub_add_cancel]⟩
end Union

section Comparison
variable [MonoidalCategory H] [SymmetricCategory H] {G : Grading} {E M : H}
  (r : MonObj E) (z : ∀ a, OrientedBasisSpec.pi G (E ⊗ M) (degree a)) (n : ℤ)

abbrev coefficients (G : Grading) (E : H) (n : ℤ) (a : Exp) :=
  OrientedBasisSpec.pi G E (n - degree a)

abbrev homogeneous (G : Grading) (E : H) (n : ℤ) (k : ℕ) :=
  ⨁ a : Word k, coefficients G E n a.val

theorem basisOfComparison
    (F : ℕ → AddSubgroup (OrientedBasisSpec.pi G (E ⊗ M) n))
    (mono : Monotone F) (empty : F 0 = ⊥) (exhaust : ∀ y, ∃ k, y ∈ F k)
    (L : ℕ → Type) [∀ k, AddCommGroup (L k)]
    (p : ∀ k, F (k+1) →+ L k)
    (ker : ∀ k (y : F (k+1)), p k y = 0 ↔ y.val ∈ F k)
    (e : ∀ k, homogeneous G E n k ≃+ L k)
    (l : ∀ k, homogeneous G E n k →+ F (k+1))
    (top : ∀ k (a : Word k) x, p k (l k (DirectSum.of _ a x)) = e k (DirectSum.of _ a x))
    (action : ∀ a x, G.rep n _ (l (weight a) (DirectSum.of _ ⟨a,rfl⟩ x)).val =
      eqToHom (congrArg G.S (sub_add_cancel n (degree a)).symm) ≫
      (G.add (n-degree a) (degree a)).hom ≫ G.rep _ E x ▷ G.S (degree a) ≫
        extend (G := G) r (z a)) :
    BasisAt (G := G) r degree M z n := by
  have eq (k) (x : homogeneous G E n k) : p k (l k x) = e k x := by
    have h : (p k).comp (l k) = (e k).toAddMonoidHom :=
      DirectSum.addHom_ext (top k)
    exact DFunLike.congr_fun h x
  let u := fun k => (F (k+1)).subtype.comp (l k)
  have bij : Function.Bijective (DirectSum.toAddMonoid u) := by
    refine assembleWeights F mono empty exhaust u (fun k x => (l k x).property) ?_ ?_
    · intro k x hx
      apply (e k).injective
      rw [map_zero, ← eq]
      exact (ker k _).mpr hx
    · intro k y hy
      let t : F (k+1) := ⟨y,hy⟩
      refine ⟨(e k).symm (p k t), (ker k (t - l k _)).mp ?_⟩
      rw [map_sub,eq,AddEquiv.apply_symm_apply,sub_self]
  refine ⟨(DirectSum.sigmaFiberAddEquiv weight).trans
    (AddEquiv.ofBijective (DirectSum.toAddMonoid u) bij),fun a x => ?_⟩
  simp only [AddEquiv.trans_apply,DirectSum.sigmaFiberAddEquiv_of,
    AddEquiv.ofBijective_apply,DirectSum.toAddMonoid_of]
  unfold u
  simp only [AddMonoidHom.comp_apply,AddSubgroup.subtype_apply]
  refine Eq.trans ?_ (action a x)
  congr 4
  exact congrArg (fun dec : DecidableEq (Word (weight a)) =>
    @DirectSum.of (Word (weight a)) (fun i => coefficients G E n i.val) _ dec ⟨a,rfl⟩)
    (Subsingleton.elim _ _)
end Comparison

section
variable [MonoidalCategory H] [SymmetricCategory H] (G : Grading) (E : H) (n : ℤ)

abbrev coeff (k : ℕ) := OrientedBasisSpec.pi G E (n - d k)

def transport (k : ℕ) (a : Word k) :
    coefficients G E n a.val ≃+ coeff G E n k := by
  rcases a with ⟨a,rfl⟩
  exact AddEquiv.refl _

theorem groupByWeight (k : ℕ) :
    ∃ q : homogeneous G E n k ≃+ (Word k →₀ coeff G E n k),
      ∀ a x, q (DirectSum.of _ a x) = Finsupp.single a (transport G E n k a x) := by
  let q := finsuppLEquivDirectSum ℤ (coeff G E n k) (Word k)
  let t := transport G E n k
  refine ⟨(DirectSum.congrAddEquiv t).trans q.symm.toAddEquiv,fun a x => ?_⟩
  change q.symm (DirectSum.map (fun i => (t i).toAddMonoidHom) (DirectSum.of _ a x)) = _
  rw [DirectSum.map_of]
  exact finsuppLEquivDirectSum_symm_lof ℤ _ _ a (t a x)
end

section
open scoped TensorProduct
variable [MonoidalCategory H] [SymmetricCategory H] (G : Grading) (E : H) (n : ℤ)

/-- Match the graded sum used in BasisAt to the actual tensor of the
integral cellular chain group at any sufficiently large rank. -/
theorem gradedLayers {A : ThomLevels.Utower} {b : Tables A} {r : ℕ} {hr : 0 < r}
    (h : StableLayers A b r hr) :
    ∃ w : CWStructure (A.level r), letI := w
      (∀ i, IsEmpty (Cell (A.level r) (2*i+1))) ∧
      ∀ k, ∀ hk : k ≤ r, let m := deg r k
           let X := ↥(A.level r)
           let j : skeletalSpace X (m+1) ⟶ T A r := TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩
           let p := homologyMap (projection (ordinaryFunctor ℤ ℤ) (skeletalPair X m)) (m : ℤ)
           ∃ lift : Word k → HZ (skeletalSpace X (m+1)) m,
             (∀ a, (homologyFunctor ℤ ℤ (m : ℤ)).map j (lift a) =
               b r k hr ((ThomHomology.forgetLength hk).symm a)) ∧
             ∃ e : homogeneous G E n k ≃+ chainGroup X ℤ ℤ m ⊗[ℤ] coeff G E n k,
               ∀ a v, e (DirectSum.of _ a v) = p (lift a) ⊗ₜ[ℤ] transport G E n k a v := by
  obtain ⟨w,odd,hw⟩ := h
  refine ⟨w,odd,fun k hk => ?_⟩
  obtain ⟨l,hl,iso⟩ := hw k hk
  obtain ⟨e,he⟩ := iso (coeff G E n k)
  obtain ⟨q,hq⟩ := groupByWeight G E n k
  exact ⟨l,hl,q.trans e,fun a v => by rw [AddEquiv.trans_apply,hq,he]⟩
end

section
variable [ModelCategory C] [MonoidalCategory C] [SymmetricCategory C]
  [(cofibrantObjects C).IsMonoidal] [MonoidalCategory H] [SymmetricCategory H]
  [D.Braided] {B : Presentation} {G : Grading} {W : MU B}
  {T : Charts B G W} {S : StageSystem T} {E : H} {r : MonObj E}
  {b : ∀ i, OrientedBasisSpec.pi G (E ⊗ X T) (d i)}
  {z : ∀ a, OrientedBasisSpec.pi G (E ⊗ W.M) (degree a)}

/-- The same lift works simultaneously for the scalar action in all degrees. -/
theorem Realized.multiples {a : Exp} (h : Realized S r b z a) :
    ∃ u : G.S (degree a) ⟶ E ⊗ level W (length a),
      Lift S r b a (length a) (degree a) u ∧
      ∀ n (x : coefficients G E n a),
        let s := eqToHom (congrArg G.S (sub_add_cancel n (degree a)).symm) ≫
          (G.add (n-degree a) (degree a)).hom ≫ G.rep _ E x ▷ G.S (degree a)
        let y := (G.rep n _).symm (s ≫ E ◁ u ≫ (α_ _ _ _).inv ≫ r.mul ▷ _)
        G.rep n _ ((G.pi n).map (E ◁ W.a (length a)) y) =
          s ≫ extend (G := G) r (z a) := by
  obtain ⟨u,hu,eq⟩ := h
  refine ⟨u,hu,fun n x => ?_⟩
  dsimp only
  rw [G.natural,Equiv.apply_symm_apply]
  unfold OrientedBasisSpec.extend
  rw [← eq, MonoidalCategory.whiskerLeft_comp]
  simp only [Category.assoc,associator_inv_naturality_right_assoc,whisker_exchange]
end

namespace Ranks
open CategoryTheory.Limits
open JointGeometry.Telescope.Specs hiding Presentation
open CategoryTheory.Functor

open OrientedThomRealizationSpec (J K evens stageComparison)

local instance : evens.Final := by
  unfold evens
  apply Monotone.final_functor_iff _ |>.mpr
  intro n
  exact ⟨⟨n⟩,show n ≤ 2*n by omega⟩

abbrev stages (Y : U) : J ⥤ K :=
  OrientedThomRealizationSpec.stages Y JointGeometry.Telescope.tailStable

/-- The free spectra on the even levels form a telescope in the stable
category, with the canonical evaluations as cocone legs. -/
theorem evenTelescope [Preadditive K] (Y : U) :
    ∃ (c : Cocone (stages Y)) (e : c.pt ≅ L.obj Y),
      TelescopeSpec.Tel _ c ∧
      ∀ i, c.ι.app i ≫ e.hom = L.map (approximationMap Y (2*i.down)) := by
  obtain ⟨h,hs⟩ := JointGeometry.Telescope.stabilization.{0}
  obtain ⟨comp,hpi⟩ := hs Y
  let t := fun n => step Y n (h Y)
  let F := Functor.ofSequence t
  let c : Cocone F := ⟨L.obj Y,NatTrans.ofSequence
    (fun n => L.map (approximationMap Y n)) (by
      intro n
      erw [Functor.ofSequence_map_homOfLE_succ,Functor.const_obj_map,Category.comp_id]
      exact comp n)⟩
  refine ⟨c.whisker evens,Iso.refl _,?_,fun i => ?_⟩
  · apply Telescope.ofPi
    intro j
    let P := localizedPi j
    obtain ⟨d,e,⟨hd⟩,he⟩ := hpi j
    let R := Functor.ofSequence (fun n => P.map (t n))
    let a : F ⋙ P ⟶ R := NatTrans.ofSequence (fun n => 𝟙 _) (by
      intro n
      simp only [F,R,Functor.comp_map,Functor.ofSequence_map_homOfLE_succ,
        Category.id_comp,Category.comp_id])
    let : ∀ n, IsIso (a.app n) := fun n => inferInstanceAs (IsIso (𝟙 (R.obj n)))
    let : IsIso a := NatIso.isIso_of_isIso_app a
    have hc : IsColimit (P.mapCocone c) := by
      let b := (Cocone.precompose a).obj d
      have hb : IsColimit b := (IsColimit.precomposeHomEquiv (asIso a) _).symm hd
      refine IsColimit.ofIsoColimit hb (Cocone.ext e ?_)
      intro n
      change (𝟙 _ ≫ d.ι.app n) ≫ e.hom = _
      rw [Category.id_comp]
      exact he n
    exact ⟨(Functor.Final.isColimitWhiskerEquiv evens (P.mapCocone c)).symm hc⟩
  · exact Category.comp_id _

open OrientedThomDoubleShift (freeSpectrum_ext start_eval)

/-- The canonical map into the sequential approximation and the chosen
evaluation on the free generator give the same cocone leg. -/
lemma free_evaluation [ModelCategory C] {Y : U} {n : ℕ} (g : Generator Y n) :
    freeExtension n g.P (Y.property n) g.gen ≫ g.includeLevel = approximationMap Y n := by
  apply ObjectProperty.hom_ext
  apply freeSpectrum_ext (Y.property n) n
  intro x
  exact ((congrArg (g.includeLevel.hom.level n) (start_eval n g.P (Y.property n) g.gen x)).trans
    (g.eval x)).trans (start_eval n Y (Y.property n) (BasedMap.id _) x).symm

section
variable [ModelCategory C] [MonoidalCategory C] [SymmetricCategory C]
  [(cofibrantObjects C).IsMonoidal] [MonoidalCategory H] [SymmetricCategory H]
  [D.Braided] {B : Presentation} (W : MU B)

theorem levelIso (i : ℕ) :
    ∃ v : L.obj (approximation W.Y (2*i)) ≅ B.res.functor.obj (level W i),
      v.hom = stageComparison W i ∧
      v.hom ≫ B.res.functor.map (W.a i) ≫ W.e.hom = L.map (approximationMap W.Y (2*i)) := by
  have := OrientedThomRealization.stage_iso W i
  refine ⟨asIso (stageComparison W i),rfl,?_⟩
  change stageComparison W i ≫ B.res.functor.map (W.a i) ≫ W.e.hom = _
  rw [stageComparison,Category.assoc,Category.assoc,W.incl,← L.map_comp,free_evaluation]
end

section
variable [ModelCategory C] [MonoidalCategory C] [SymmetricCategory C]
  [(cofibrantObjects C).IsMonoidal] [MonoidalCategory H] [SymmetricCategory H]
  [D.Braided]
/-- Pull a telescope back along an equivalence using specified representatives
and legs at every index and at its limit. -/
theorem represent [Preadditive K] (B : Presentation)
    {Dg : J ⥤ K} (c : Cocone Dg) (hc : TelescopeSpec.Tel _ c)
    (Y : J → H) (M : H) (a : ∀ i, Y i ⟶ M)
    (s : ∀ i, Dg.obj i ≅ B.res.functor.obj (Y i)) (t : c.pt ≅ B.res.functor.obj M)
    (ha : ∀ i, (s i).hom ≫ B.res.functor.map (a i) = c.ι.app i ≫ t.hom) :
    ∃ (F : J ⥤ H) (v : Cocone F), TelescopeSpec.Tel _ (B.res.functor.mapCocone v) ∧
      ∃ (e : v.pt ≅ M) (q : ∀ i, F.obj i ≅ Y i),
        (∀ i, v.ι.app i ≫ e.hom = (q i).hom ≫ a i) ∧
        ∀ i j (f : i ⟶ j),
          (s i).hom ≫ B.res.functor.map ((q i).inv ≫ F.map f ≫ (q j).hom) =
            Dg.map f ≫ (s j).hom := by
  let R := B.res.functor
  let F : J ⥤ H := {
    obj := Y
    map := fun {i j} f => R.preimage ((s i).inv ≫ Dg.map f ≫ (s j).hom)
    map_id := by
      intro i
      apply R.map_injective
      rw [R.map_preimage,Dg.map_id,Category.id_comp,Iso.inv_hom_id,R.map_id]
    map_comp := by
      intro i j k f g
      apply R.map_injective
      simp only [R.map_comp,R.map_preimage,Dg.map_comp,Category.assoc,Iso.hom_inv_id_assoc] }
  have fac {i j} (f : i ⟶ j) : R.map (F.map f) = (s i).inv ≫ Dg.map f ≫ (s j).hom :=
    R.map_preimage _
  let v : Cocone F := ⟨M,⟨a,by
    intro i j f
    change F.map f ≫ a j = a i ≫ 𝟙 M
    rw [Category.comp_id]
    apply R.map_injective
    rw [R.map_comp,fac,Category.assoc,Category.assoc,ha,← Category.assoc (Dg.map f),
      c.w,← ha,Iso.inv_hom_id_assoc]⟩⟩
  let u : F ⋙ R ≅ Dg := NatIso.ofComponents (fun i => (s i).symm) (by
    intro i j f
    change R.map (F.map f) ≫ (s j).inv = (s i).inv ≫ _
    rw [fac,Category.assoc,Category.assoc,Iso.hom_inv_id,Category.comp_id])
  refine ⟨F,v,Telescope.transfer hc u t ?_,Iso.refl _,fun _ => Iso.refl _,fun i => ?_,?_⟩
  · intro i
    change (s i).inv ≫ c.ι.app i ≫ t.hom = R.map (a i)
    rw [← ha,Iso.inv_hom_id_assoc]
  · exact (Category.comp_id (a i)).trans (Category.id_comp _).symm
  · intro i j f
    change (s i).hom ≫ R.map (𝟙 _ ≫ F.map f ≫ 𝟙 _) = _
    rw [Category.id_comp,Category.comp_id,fac,Iso.hom_inv_id_assoc]
end

section
variable [ModelCategory C] [MonoidalCategory C] [SymmetricCategory C]
  [(cofibrantObjects C).IsMonoidal] [MonoidalCategory H] [SymmetricCategory H]
  [D.Braided] {B : Presentation} (W : MU B)

def Canonical (F : J ⥤ H) (q : ∀ i, F.obj i ≅ level W i.down) : Prop :=
  ∀ i j (f : i ⟶ j),
    stageComparison W i.down ≫ B.res.functor.map ((q i).inv ≫ F.map f ≫ (q j).hom) =
      (stages W.Y).map f ≫ stageComparison W j.down

lemma thomTelescope [Preadditive K] :
    ∃ (F : J ⥤ H) (v : Cocone F), TelescopeSpec.Tel _ (B.res.functor.mapCocone v) ∧
      ∃ (e : v.pt ≅ W.M) (q : ∀ i, F.obj i ≅ level W i.down),
        (∀ i, v.ι.app i ≫ e.hom = (q i).hom ≫ W.a i.down) ∧ Canonical W F q := by
  obtain ⟨c,e,hc,hv⟩ := evenTelescope W.Y
  choose s hs he using levelIso W
  have leg (i : J) : (s i.down).hom ≫ B.res.functor.map (W.a i.down) =
      c.ι.app i ≫ (e ≪≫ W.e.symm).hom := by
    simp only [Iso.trans_hom,Iso.symm_hom]
    rw [← Category.assoc (c.ι.app i),hv,← he,
      Category.assoc,Category.assoc,W.e.hom_inv_id,Category.comp_id]
  obtain ⟨F,v,hv',a,q,hq,hf⟩ := represent B c hc (fun i => level W i.down) W.M
    (fun i => W.a i.down) (fun i => s i.down) (e ≪≫ W.e.symm) leg
  refine ⟨F,v,hv',a,q,hq,fun i j f => ?_⟩
  rw [← hs,← hs]
  exact hf i j f

/-- Homology is continuous on this telescope for an arbitrary coefficient
spectrum, in every total degree. -/
theorem rankColimit (hB : B.coherent) :
    ∃ (F : J ⥤ H) (v : Cocone F) (e : v.pt ≅ W.M) (q : ∀ i, F.obj i ≅ level W i.down),
      (∀ i, v.ι.app i ≫ e.hom = (q i).hom ≫ W.a i.down) ∧
      Canonical W F q ∧ ∀ (G : Grading) (E : H) (n : ℤ),
        Nonempty (IsColimit ((tensorLeft E ⋙ G.pi n).mapCocone v)) := by
  let : Preadditive K := JointGeometry.EM.StablePreadditivity.existsPreadditive.some
  obtain ⟨F,v,hv,e,q,legs,can⟩ := thomTelescope W
  refine ⟨F,v,e,q,legs,can,fun G E n => ?_⟩
  obtain ⟨hc⟩ := OrientedThomContinuity.colimit B G E hB (B.res.functor.mapCocone v) hv n
  let i : B.res.functor ⋙ OrientedCapLayers.repGroup B G E n ≅ tensorLeft E ⋙ G.pi n :=
    isoWhiskerRight B.res.unitIso.symm (tensorLeft E ⋙ G.pi n) ≪≫
    (tensorLeft E ⋙ G.pi n).leftUnitor
  exact ⟨IsColimit.mapCoconeEquiv i (c := v) hc⟩

abbrev homology (G : Grading) (E : H) (n : ℤ) := tensorLeft E ⋙ G.pi n

/-- A single system of maps for all generalized homology theories. Equality
of classes in the target is detected already at a common finite rank. -/
structure System where
  push : ∀ {i j : ℕ}, i ≤ j → (level W i ⟶ level W j)
  canonical : ∀ {i j : ℕ} (h : i ≤ j), OrientedThomRealizationSpec.Canonical W h (push h)
  refl : ∀ i, push (le_refl i) = 𝟙 _
  trans : ∀ {i j k : ℕ} (h : i ≤ j) (l : j ≤ k), push h ≫ push l = push (h.trans l)
  leg : ∀ {i j : ℕ} (h : i ≤ j), push h ≫ W.a j = W.a i
  cover : ∀ (G : Grading) (E : H) (n : ℤ) (x : (homology G E n).obj W.M),
    ∃ i, ∃ y : (homology G E n).obj (level W i), (homology G E n).map (W.a i) y = x
  detect : ∀ (G : Grading) (E : H) (n : ℤ) (i : ℕ) (x : (homology G E n).obj (level W i)),
    (homology G E n).map (W.a i) x = 0 →
    ∃ j, ∃ h : i ≤ j, (homology G E n).map (push h) x = 0

theorem directedUnion (hB : B.coherent) : Nonempty (System W) := by
  obtain ⟨F,v,e,q,legs,can,all⟩ := rankColimit W hB
  let p : ∀ {i j : ℕ}, i ≤ j → (level W i ⟶ level W j) :=
    fun {i j} h => (q ⟨i⟩).inv ≫ F.map (homOfLE h) ≫ (q ⟨j⟩).hom
  refine ⟨⟨p,fun {i j} h =>
    ⟨JointGeometry.Telescope.tailStable,can ⟨i⟩ ⟨j⟩ (homOfLE h)⟩,?_,?_,?_,?_,?_⟩⟩
  · intro i
    simp [p]
  · intro i j k h l
    simp only [p,Category.assoc,Iso.hom_inv_id_assoc,← F.map_comp_assoc]
    rfl
  · intro i j h
    unfold p
    rw [Category.assoc,Category.assoc,← legs,← Category.assoc (F.map _),v.w,legs,
      Iso.inv_hom_id_assoc]
  · intro G E n x
    let A := homology G E n
    obtain ⟨hc⟩ := all G E n
    obtain ⟨i,y,hy⟩ := Concrete.isColimit_exists_rep (F ⋙ A) hc (A.map e.inv x)
    change A.map (v.ι.app i) y = A.map e.inv x at hy
    refine ⟨i.down,A.map (q i).hom y,?_⟩
    change A.map (W.a i.down) (A.map (q i).hom y) = x
    rw [← ConcreteCategory.comp_apply,← A.map_comp,← legs,A.map_comp,
      ConcreteCategory.comp_apply,hy]
    exact ConcreteCategory.congr_hom (A.mapIso e).inv_hom_id x
  · intro G E n i x hx
    let A := homology G E n
    obtain ⟨hc⟩ := all G E n
    let y := A.map (q ⟨i⟩).inv x
    have hy : A.map (v.ι.app ⟨i⟩) y = 0 := by
      have eq : (q ⟨i⟩).inv ≫ v.ι.app ⟨i⟩ = W.a i ≫ e.inv := by
        rw [Iso.eq_comp_inv,Category.assoc,legs,Iso.inv_hom_id_assoc]
      unfold y
      rw [← ConcreteCategory.comp_apply,← A.map_comp,eq,A.map_comp,
        ConcreteCategory.comp_apply,show A.map (W.a i) x = 0 from hx,map_zero]
    obtain ⟨k,f,g,hfg⟩ := Concrete.isColimit_exists_of_rep_eq (F ⋙ A)
      (i := ⟨i⟩) (j := ⟨i⟩) hc y 0 (hy.trans (map_zero _).symm)
    rw [map_zero] at hfg
    refine ⟨k.down,show i ≤ k.down from leOfHom f,?_⟩
    change A.map ((q ⟨i⟩).inv ≫ F.map f ≫ (q k).hom) x = 0
    change A.map (F.map f) y = 0 at hfg
    rw [A.map_comp,A.map_comp,ConcreteCategory.comp_apply,ConcreteCategory.comp_apply,
      show A.map (F.map f) (A.map (q ⟨i⟩).inv x) = 0 from hfg,map_zero]

end
end Ranks

namespace Projective
open OrientedCapLayers hiding act
section
variable [MonoidalCategory H] [SymmetricCategory H] {E U V Y Z : H} (r : MonObj E)

lemma act_map (f : U ⟶ E ⊗ Y) (g : Y ⟶ Z) :
    act r f ≫ E ◁ g = act r (f ≫ E ◁ g) := by
  simp only [act, MonoidalCategory.whiskerLeft_comp, Category.assoc,
    associator_inv_naturality_right_assoc,whisker_exchange]

lemma act_pre (g : V ⟶ U) (f : U ⟶ E ⊗ Y) :
    act r (g ≫ f) = E ◁ g ≫ act r f := by
  rw [act,MonoidalCategory.whiskerLeft_comp,Category.assoc]
  rfl

lemma act_comp (f : U ⟶ E ⊗ Y) (g : Y ⟶ E ⊗ Z) :
    act r f ≫ act r g = act r (f ≫ act r g) := by
  simp only [act,MonoidalCategory.whiskerLeft_comp,Category.assoc]
  rw [← whisker_exchange_assoc,← associator_inv_naturality_right_assoc,
    associator_inv_naturality_left_assoc,← comp_whiskerRight,r.mul_assoc,
    comp_whiskerRight,comp_whiskerRight,
    pentagon_inv_inv_hom_inv_inv_assoc,← associator_inv_naturality_middle_assoc]

lemma act_shift (f : U ⟶ E ⊗ Y) (V : H) :
    act r f ▷ V ≫ (α_ E Y V).hom =
      (α_ E U V).hom ≫ act r (f ▷ V ≫ (α_ E Y V).hom) := by
  unfold act
  rw [comp_whiskerRight,comp_whiskerRight,Category.assoc,Category.assoc,
    associator_naturality_left,← pentagon_hom_hom_inv_inv_hom_assoc,
    associator_naturality_middle_assoc,MonoidalCategory.whiskerLeft_comp,Category.assoc]

lemma act_aug (f : U ⟶ E ⊗ Y) (g : Y ⟶ 𝟙_ H) :
    act r f ≫ E ◁ g ≫ (ρ_ E).hom = E ◁ (f ≫ E ◁ g ≫ (ρ_ E).hom) ≫ r.mul := by
  have eq : (α_ E E (𝟙_ H)).inv ≫ (ρ_ (E ⊗ E)).hom = E ◁ (ρ_ E).hom := by monoidal
  rw [← Category.assoc,act_map,act,Category.assoc,Category.assoc,rightUnitor_naturality,
    ← Category.assoc (α_ E E (𝟙_ H)).inv,eq]
  simp only [MonoidalCategory.whiskerLeft_comp,Category.assoc]
end

section
variable [ModelCategory C] [MonoidalCategory C] [SymmetricCategory C]
  [(cofibrantObjects C).IsMonoidal] [MonoidalCategory H] [SymmetricCategory H]
  [D.Braided] {B : Presentation} {G : Grading} {W : MU B}
  {T : Charts B G W} {E : H} {r : MonObj E} {x : Q.obj (W.g 1).F.obj ⟶ E}
  {b : ∀ i, OrientedBasisSpec.pi G (E ⊗ X T) (d i)}

lemma diagonal (hb : DualPowers T r x b) (i : ℕ) :
    IsIso ((twist G i).map (act r (G.rep _ _ (b i))) ≫ power (T := T) r x i) := by
  induction i with
  | zero =>
    change IsIso (act r (G.rep _ _ (b 0)) ≫ E ◁ epsilon T ≫ (ρ_ E).hom)
    have h := hb.1 0
    rw [dite_eq_left rfl] at h
    rw [act_aug,h,MonoidalCategory.whiskerLeft_comp,MonoidalCategory.whiskerLeft_comp,
      Category.assoc,Category.assoc,r.mul_one]
    infer_instance
  | succ i ih =>
    let z := G.rep _ _ (b (i+1))
    let g := delta T ▷ G.S (-2) ≫ (α_ _ _ _).hom ≫
      X T ◁ (reduce T ≫ x) ≫ (β_ _ _).hom
    have lin : act r z ▷ G.S (-2) ≫ capMap T r x =
        (α_ E _ _).hom ≫ act r (z ▷ G.S (-2) ≫ capMap T r x) := by
      change _ ≫ (α_ E _ _).hom ≫ act r g = _ ≫ act r (_ ≫ (α_ E _ _).hom ≫ act r g)
      rw [← Category.assoc,act_shift,Category.assoc,act_comp,Category.assoc]
    let s := (G.add (OrientedBasisSpec.d (i+1)) (-2)).symm ≪≫
      eqToIso (congrArg G.S (show OrientedBasisSpec.d (i+1) + -2 = OrientedBasisSpec.d i by unfold OrientedBasisSpec.d; omega))
    have recu : z ▷ G.S (-2) ≫ capMap T r x = s.hom ≫ G.rep _ _ (b i) := by
      simp only [s,Iso.trans_hom,Iso.symm_hom,Category.assoc]
      rw [Iso.eq_inv_comp]
      exact hb.2.2 i
    change IsIso ((twist G i).map (act r z ▷ G.S (-2)) ≫
      (twist G i).map (capMap T r x) ≫ power (T := T) r x i)
    rw [← Functor.map_comp_assoc,lin,recu,act_pre,Functor.map_comp,Functor.map_comp,
      Category.assoc,Category.assoc]
    infer_instance

lemma twistEquivalence (G : Grading) (i : ℕ) : (twist G i).IsEquivalence := by
  have : (tensorLeft (G.S (-2))).IsEquivalence :=
    tensorEquivalence ((G.add (-2) 2).symm ≪≫
      eqToIso (congrArg G.S (by decide : (-2 : ℤ)+2 = 0)) ≪≫ G.zero)
  have : (tensorRight (G.S (-2))).IsEquivalence :=
    Functor.isEquivalence_of_iso (BraidedCategory.tensorLeftIsoTensorRight _)
  induction i with
  | zero => unfold twist; infer_instance
  | succ i ih => rw [twist]; infer_instance

open Cohomology OrthogonalSpec
/-- On the projective quotient every finite lift of the prescribed dual
class induces an equivalence by left multiplication. -/
theorem quotientUnit (S : StageSystem T) (hB : B.coherent) (hx : Normalized T r x)
    (hb : DualPowers T r x b) (j : ℕ) :
    ∃ (K : CW.{0}) (D : ConeModel (A := cw j) (X := cw (j+1)) (inc j) K)
      (R : Free 0 K.val) (q : (S.U (j+1)).F.obj ⟶ R.F.obj),
      (∀ z, (show Map _ _ from q).level 0 ((S.U (j+1)).gen z) =
        R.gen (D.fromCone (coneInclusion (inc j) z))) ∧
      ∀ v : G.S (OrientedBasisSpec.d (j+1)) ⟶ E ⊗ Y S (j+1),
        v ≫ E ◁ u S (j+1) = G.rep _ _ (b (j+1)) →
        IsIso (act r v ≫ E ◁ Q.map q) := by
  obtain ⟨K,D,R,q,e,hq,eq⟩ := OrientedCapLayers.Words.sphere_comparison S r x hB hx j
  refine ⟨K,D,R,q,hq,fun v hv => ?_⟩
  have := twistEquivalence G (j+1)
  apply (isIso_iff_of_reflects_iso _ (twist G (j+1))).mp
  apply (isIso_comp_right_iff _ e.hom).mp
  rw [Functor.map_comp,Category.assoc,← eq,← Functor.map_comp_assoc,act_map,hv]
  exact diagonal hb _

end

section Products
open BraidedCategory
variable [MonoidalCategory H] [SymmetricCategory H] {E U V Y Z : H} (r : MonObj E)

def beside (Y : H) (g : V ⟶ E ⊗ Z) : Y ⊗ V ⟶ E ⊗ Y ⊗ Z :=
  Y ◁ g ≫ (α_ Y E Z).inv ≫ (β_ Y E).hom ▷ Z ≫ (α_ E Y Z).hom

lemma beside_iso (Y : H) (g : V ⟶ E ⊗ Z) (hg : IsIso (act r g)) :
    IsIso (act r (beside Y g)) := by
  have eq : beside Y g =
      (β_ Y V).hom ≫ (g ▷ Y ≫ (α_ E Z Y).hom) ≫ E ◁ (β_ Y Z).inv := by
    rw [Category.assoc,← braiding_naturality_right_assoc,braiding_tensor_right_hom]
    simp only [Category.assoc,Iso.inv_hom_id_assoc,
      ← MonoidalCategory.whiskerLeft_comp,Iso.hom_inv_id,whiskerLeft_id,Category.comp_id,beside]
  have hi : IsIso (act r (g ▷ Y ≫ (α_ E Z Y).hom)) := by
    apply (isIso_comp_left_iff (α_ E V Y).hom _).mp
    rw [← act_shift]
    infer_instance
  rw [eq,act_pre,← act_map]
  infer_instance

lemma cross_iso (f : U ⟶ E ⊗ Y) (g : V ⟶ E ⊗ Z)
    (hf : IsIso (act r f)) (hg : IsIso (act r g)) :
    IsIso (act r ((f ⊗ₘ g) ≫ tensorμ E Y E Z ≫ r.mul ▷ (Y ⊗ Z))) := by
  have h : (f ⊗ₘ g) ≫ tensorμ E Y E Z ≫ r.mul ▷ (Y ⊗ Z) =
      (f ▷ V ≫ (α_ E Y V).hom) ≫ act r (beside Y g) := by
    simp only [MonoidalCategory.tensorHom_def,tensorμ,Category.assoc,act,beside,
      MonoidalCategory.whiskerLeft_comp,associator_naturality_right_assoc]
  have hi : IsIso (act r (f ▷ V ≫ (α_ E Y V).hom)) := by
    apply (isIso_comp_left_iff (α_ E U V).hom _).mp
    rw [← act_shift]
    infer_instance
  have := beside_iso r Y g hg
  rw [h,← act_comp]
  infer_instance
end Products

section
open Cohomology OrthogonalSpec
variable [ModelCategory C] [MonoidalCategory C] [SymmetricCategory C]
  [(cofibrantObjects C).IsMonoidal] [MonoidalCategory H] [SymmetricCategory H]
  [D.Braided] {B : Presentation} {G : Grading} {W : MU B}
  {T : Charts B G W} (S : StageSystem T) {E : H} {r : MonObj E}
  {x : Q.obj (W.g 1).F.obj ⟶ E}
  {b : ∀ i, OrientedBasisSpec.pi G (E ⊗ X T) (OrientedBasisSpec.d i)}

theorem factorLift (hB : B.coherent) (hx : Normalized T r x) (hb : DualPowers T r x b)
    {a : Exp} {k : ℕ} {n : ℤ} {l : G.S n ⟶ E ⊗ level W k} (h : Lift S r b a k n l) :
    ∃ (A P : H) (f : A ⟶ level W k) (p : A ⟶ P) (y : G.S n ⟶ E ⊗ A),
      Source S a k A P f p ∧ y ≫ E ◁ f = l ∧ IsIso (act r y ≫ E ◁ p) := by
  induction h with
  | unit v hv h =>
    let w := Functor.LaxMonoidal.ε D ≫ Q.map v
    let y := eqToHom (congrArg G.S h) ≫ G.zero.hom ≫ r.one ≫ (ρ_ E).inv
    refine ⟨_,_,_,_,y,Source.unit w (by unfold w; rw [hv]),?_,?_⟩
    · unfold y
      have eq : (λ_ (𝟙_ H)).inv = (ρ_ (𝟙_ H)).inv := by monoidal
      rw [MonoidalCategory.tensorHom_def,eq,rightUnitor_inv_naturality r.one]
      simp only [Category.assoc,w]
    · apply (isIso_comp_right_iff _ (ρ_ E).hom).mp
      rw [Category.assoc,act_aug]
      simp only [y,whiskerLeft_id,Category.id_comp,Category.assoc,Iso.inv_hom_id,
        Category.comp_id,MonoidalCategory.whiskerLeft_comp,r.mul_one]
      infer_instance
  | gen j v hv =>
    obtain ⟨K,D',R,q,hq,iso⟩ := quotientUnit S hB hx hb (j+1)
    let s := eqToIso (congrArg G.S (show OrientedBasisSpec.d (j+1) =
      OrientedBasisSpec.d (j+2) + -2 by unfold OrientedBasisSpec.d; omega)) ≪≫ G.add _ _
    refine ⟨_,_,_,_,s.hom ≫ v ▷ G.S (-2) ≫ (α_ _ _ _).hom,
      Source.gen j K cw_mem (fun m => (ComplexProjective.inc (Nat.le_succ m)).continuous)
        D' R q hq,?_,?_⟩
    · simp only [fromStage,s,Iso.trans_hom,eqToIso.hom,Category.assoc]
    · have hi := iso v hv
      rw [act_pre,Category.assoc,act_map,Category.assoc,← associator_naturality_middle,
        ← Category.assoc (v ▷ _),← comp_whiskerRight]
      have hh : IsIso (act r ((v ≫ E ◁ Q.map q) ▷ G.S (-2) ≫ (α_ _ _ _).hom)) := by
        apply (isIso_comp_left_iff (α_ E (G.S (OrientedBasisSpec.d (j+2))) (G.S (-2))).hom _).mp
        rw [← act_shift,← act_map]
        infer_instance
      infer_instance
  | @mul a c k l i j n u v hu hv h ihu ihv =>
    obtain ⟨A,P,f,p,y,sy,ey,iy⟩ := ihu
    obtain ⟨A',P',g,q,z,sz,ez,iz⟩ := ihv
    refine ⟨_,_,_,_,product (G := G) r h y z (𝟙 _),Source.mul sy sz,?_,?_⟩
    · rw [product_map (G := G) r h y z _ f g _ (block W k l) (Category.id_comp _).symm,ey,ez]
    · rw [act_map,product_map (G := G) r h y z _ p q _ (𝟙 _)
        ((Category.comp_id _).trans (Category.id_comp _).symm)]
      rw [act_map] at iy iz
      have hc := cross_iso r _ _ iy iz
      unfold product
      rw [tensorHom_id,act_pre,act_pre]
      infer_instance

/-- The entire word is carried by the product of its finite projective
inputs, with invertible coefficient map to the smash of their quotients. -/
theorem wordSources (hB : B.coherent) (hx : Normalized T r x) (hb : DualPowers T r x b)
    (hs : Supported S b) (z : ∀ a, OrientedBasisSpec.pi G (E ⊗ W.M) (degree a))
    (hz : OrientedThomWordsSpec.Words (G := G) r W
      (fun j => lower T (reduce T ≫ W.a 1) (j+1) (b (j+2))) z)
    (a : Exp) :
    ∃ (A P : H) (f : A ⟶ level W (length a)) (p : A ⟶ P)
      (y : G.S (degree a) ⟶ E ⊗ A),
      Source S a (length a) A P f p ∧
      act r y ≫ E ◁ (f ≫ W.a (length a)) = OrientedBasisSpec.extend (G := G) r (z a) ∧
      IsIso (act r y ≫ E ◁ p) := by
  obtain ⟨l,hl,el⟩ := finiteWords S r b z hs hz a
  obtain ⟨A,P,f,p,y,hy,ey,iy⟩ := factorLift S hB hx hb hl
  refine ⟨A,P,f,p,y,hy,?_,iy⟩
  rw [act_map,MonoidalCategory.whiskerLeft_comp,← Category.assoc y,ey,el]
  rfl
end
end Projective

namespace Ranks
abbrev Allowed (i : ℕ) := {a : Exp // length a ≤ i}

section
variable (A : Exp → Type) [∀ a, AddCommGroup (A a)]

abbrev Terms (i : ℕ) := ⨁ a : Allowed i, A a.val

def includeTerms (i : ℕ) : Terms A i →+ (⨁ a, A a) :=
  DirectSum.toAddMonoid fun a => DirectSum.of A a.val

def pad {i j : ℕ} (h : i ≤ j) : Terms A i →+ Terms A j :=
  DirectSum.toAddMonoid fun a => DirectSum.of (fun a : Allowed j => A a.val) (⟨a.val,a.property.trans h⟩ : Allowed j)

lemma pad_include {i j : ℕ} (h : i ≤ j) (x : Terms A i) :
    includeTerms A j (pad A h x) = includeTerms A i x := by
  induction x using DirectSum.induction_on with
  | zero => simp
  | of a x => simp only [includeTerms,pad,DirectSum.toAddMonoid_of]
  | add x y hx hy => rw [map_add,map_add,hx,hy,map_add]

lemma bounded (x : ⨁ a, A a) (k : ℕ) :
    ∃ i, k ≤ i ∧ ∃ y, includeTerms A i y = x := by
  induction x using DirectSum.induction_on with
  | zero => exact ⟨k,le_rfl,0,map_zero _⟩
  | of a x =>
    exact ⟨max k (length a),le_max_left _ _,DirectSum.of _ ⟨a,le_max_right _ _⟩ x,
      DirectSum.toAddMonoid_of _ _ _⟩
  | add x y hx hy =>
    obtain ⟨i,hi,z,rfl⟩ := hx
    obtain ⟨j,hj,w,rfl⟩ := hy
    refine ⟨max i j,hi.trans (le_max_left _ _),
      pad A (le_max_left _ _) z + pad A (le_max_right _ _) w,?_⟩
    rw [map_add,pad_include,pad_include]
end

section
variable [ModelCategory C] [MonoidalCategory C] [SymmetricCategory C]
  [(cofibrantObjects C).IsMonoidal] [MonoidalCategory H] [SymmetricCategory H]
  [D.Braided] {B : Presentation} {W : MU B} (R : System W) (G : Grading) (E : H) (n : ℤ)
  {A : Exp → Type} [∀ a, AddCommGroup (A a)]
  (u : ∀ a, A a →+ (homology G E n).obj (level W (length a)))

def assembleRank (i : ℕ) : Terms A i →+ (homology G E n).obj (level W i) :=
  DirectSum.toAddMonoid fun a =>
    ((homology G E n).map (R.push a.property)).hom.comp (u a.val)

def assembleStable : (⨁ a, A a) →+ (homology G E n).obj W.M :=
  DirectSum.toAddMonoid fun a =>
    ((homology G E n).map (W.a (length a))).hom.comp (u a)

lemma stable_of (dec : DecidableEq Exp) (a : Exp) (x : A a) :
    assembleStable G E n u (@DirectSum.of Exp A _ dec a x) =
      (homology G E n).map (W.a (length a)) (u a x) := by
  refine Eq.trans (congrArg (fun d => assembleStable G E n u (@DirectSum.of Exp A _ d a x))
    (Subsingleton.elim dec (inferInstance : DecidableEq Exp))) ?_
  exact DirectSum.toAddMonoid_of (β := A) (fun i =>
    ((homology G E n).map (W.a (length i))).hom.comp (u i)) a x

lemma rank_leg (i : ℕ) (x : Terms A i) :
    (homology G E n).map (W.a i) (assembleRank R G E n u i x) =
      assembleStable G E n u (includeTerms A i x) := by
  induction x using DirectSum.induction_on with
  | zero => rw [map_zero,map_zero,map_zero,map_zero]
  | add x y hx hy => rw [map_add,map_add,hx,hy,map_add,map_add]
  | of a x =>
    simp only [assembleRank,assembleStable,includeTerms,DirectSum.toAddMonoid_of,
      AddMonoidHom.comp_apply]
    exact ConcreteCategory.congr_hom
      (((homology G E n).map_comp (R.push a.property) (W.a i)).symm.trans
        (congrArg (homology G E n).map (R.leg a.property))) (u _ x)

lemma rank_pad {i j : ℕ} (h : i ≤ j) (x : Terms A i) :
    (homology G E n).map (R.push h) (assembleRank R G E n u i x) =
      assembleRank R G E n u j (pad A h x) := by
  induction x using DirectSum.induction_on with
  | zero => rw [map_zero,map_zero,map_zero,map_zero]
  | add x y hx hy => rw [map_add,map_add,hx,hy,map_add,map_add]
  | of a x =>
    simp only [assembleRank,pad,DirectSum.toAddMonoid_of,AddMonoidHom.comp_apply]
    exact ConcreteCategory.congr_hom
      (((homology G E n).map_comp (R.push a.property) (R.push h)).symm.trans
        (congrArg (homology G E n).map (R.trans a.property h))) (u _ x)

/-- A finite relation only needs to be tested after padding all its
monomials to a common positive rank. -/
theorem stableBijective
    (hr : ∀ i, 0 < i → Function.Bijective (assembleRank R G E n u i)) :
    Function.Bijective (assembleStable G E n u) := by
  constructor
  · apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    obtain ⟨i,hi,y,rfl⟩ := bounded A x 1
    rw [← rank_leg R] at hx
    obtain ⟨j,h,hj⟩ := R.detect G E n i _ hx
    rw [rank_pad] at hj
    have hy := (hr j (hi.trans h)).1 (hj.trans (map_zero _).symm)
    rw [← pad_include A h,hy,map_zero]
  · intro x
    obtain ⟨i,y,rfl⟩ := R.cover G E n x
    let h := Nat.le_succ i
    obtain ⟨z,hz⟩ := (hr (i+1) (Nat.succ_pos i)).2 ((homology G E n).map (R.push h) y)
    refine ⟨includeTerms A (i+1) z,?_⟩
    rw [← rank_leg R,hz]
    exact ConcreteCategory.congr_hom
      (((homology G E n).map_comp (R.push h) (W.a _)).symm.trans
        (congrArg (homology G E n).map (R.leg h))) y
end

section Graded
open scoped TensorProduct
variable {I : Type} [DecidableEq I] {A : I → Type} [∀ i, AddCommGroup (A i)]
  {Y : Type} [AddCommGroup Y] (w : I → ℕ)
  (V : ℕ → Type) [∀ k, AddCommGroup (V k)] [∀ k, Module ℤ (V k)]
  (C : ℕ → Type) [∀ k, AddCommGroup (C k)]

abbrev Fiber (k : ℕ) := {i // w i = k}

lemma tensorColumns (k : ℕ) (t : Module.Basis (Fiber w k) ℤ (V k))
    (e : ∀ i : Fiber w k, A i.val ≃+ C k) :
    ∃ m : (⨁ i : Fiber w k, A i.val) ≃+ V k ⊗[ℤ] C k,
      ∀ i x, m (DirectSum.of _ i x) = t i ⊗ₜ[ℤ] e i x := by
  let q := finsuppLEquivDirectSum ℤ (C k) (Fiber w k)
  let a := TensorProduct.equivFinsuppOfBasisLeft (N := C k) t
  let m := ((DirectSum.congrAddEquiv e).trans q.symm.toAddEquiv).trans ⟨a.symm.toEquiv,fun x y => map_add a.symm x y⟩
  refine ⟨m,fun i x => ?_⟩
  change a.symm (q.symm (DirectSum.map (fun j => (e j).toAddMonoidHom) (DirectSum.of _ i x))) = _
  rw [DirectSum.map_of]
  have h : q.symm (DirectSum.of (fun _ => C k) i (e i x)) = Finsupp.single i (e i x) :=
    finsuppLEquivDirectSum_symm_lof ℤ _ _ i (e i x)
  change a.symm (q.symm (DirectSum.of (fun _ => C k) i (e i x))) = _
  rw [h]
  unfold a
  rw [TensorProduct.equivFinsuppOfBasisLeft_symm_apply,Finsupp.sum_single_index (by simp)]

theorem bijectiveOfColumns (u : ∀ i, A i →+ Y)
    (F : ℕ → AddSubgroup Y) (mono : Monotone F) (empty : F 0 = ⊥)
    (exhaust : ∀ y, ∃ k, y ∈ F k) (t : ∀ k, Module.Basis (Fiber w k) ℤ (V k))
    (p : ∀ k, F (k+1) →+ V k ⊗[ℤ] C k)
    (ker : ∀ k (y : F (k+1)), p k y = 0 ↔ y.val ∈ F k)
    (support : ∀ k (i : Fiber w k) x, u i.val x ∈ F (k+1))
    (top : ∀ k (i : Fiber w k), ∃ e : A i.val ≃+ C k,
      ∀ x, p k ⟨u i.val x,support k i x⟩ = t k i ⊗ₜ[ℤ] e x) :
    Function.Bijective (DirectSum.toAddMonoid u) := by
  choose e he using top
  choose m hm using fun k => tensorColumns w V C k (t k) (e k)
  let l (k : ℕ) := DirectSum.toAddMonoid (β := fun i : Fiber w k => A i.val)
    (fun i => (u i.val).codRestrict (F (k+1)) (support k i))
  have eq (k) (x) : p k (l k x) = m k x := by
    have h : (p k).comp (l k) = (m k).toAddMonoidHom := by
      apply DirectSum.addHom_ext
      intro i x
      change p k (l k (DirectSum.of _ i x)) = m k (DirectSum.of _ i x)
      unfold l
      rw [hm,DirectSum.toAddMonoid_of]
      exact he k i x
    exact DFunLike.congr_fun h x
  let s := fun k => (F (k+1)).subtype.comp (l k)
  have bij : Function.Bijective (DirectSum.toAddMonoid s) := by
    refine assembleWeights F mono empty exhaust s (fun k x => (l k x).property) ?_ ?_
    · intro k x hx
      exact (m k).injective ((eq k x).symm.trans (((ker k _).mpr hx).trans (map_zero _).symm))
    · intro k y hy
      let z : F (k+1) := ⟨y,hy⟩
      refine ⟨(m k).symm (p k z), (ker k (z - l k _)).mp ?_⟩
      rw [map_sub,eq,AddEquiv.apply_symm_apply,sub_self]
  let a := DirectSum.sigmaFiberAddEquiv (β := A) w
  have h : DirectSum.toAddMonoid u = (DirectSum.toAddMonoid s).comp a.toAddMonoidHom := by
    apply DirectSum.addHom_ext
    intro i x
    change _ = DirectSum.toAddMonoid s (a (DirectSum.of _ i x))
    unfold a
    rw [DirectSum.toAddMonoid_of,DirectSum.sigmaFiberAddEquiv_of,DirectSum.toAddMonoid_of]
    simp only [s,l,AddMonoidHom.comp_apply,DirectSum.toAddMonoid_of]
    rfl
  rw [h]
  exact bij.comp a.bijective
end Graded

section Assembly
variable [MonoidalCategory H] [SymmetricCategory H] (G : Grading) (E : H) (n : ℤ)

def sphereShift (k : ℤ) : G.S n ≅ G.S (n-k) ⊗ G.S k :=
  eqToIso (congrArg G.S (sub_add_cancel n k).symm) ≪≫ G.add (n-k) k

lemma shift (k : ℤ) :
    ∃ s : OrientedBasisSpec.pi G E (n-k) ≃+ OrientedBasisSpec.pi G (E ⊗ G.S k) n,
      ∀ x, G.rep n _ (s x) = (sphereShift G n k).hom ≫ G.rep _ E x ▷ G.S k := by
  obtain ⟨pre,bip,z⟩ := additiveCategory
  let F := tensorRight (G.S k)
  have : (tensorLeft (G.S k)).IsEquivalence :=
    tensorEquivalence ((G.add k (-k)).symm ≪≫ eqToIso (congrArg G.S (add_neg_cancel k)) ≪≫ G.zero)
  have : F.IsEquivalence :=
    Functor.isEquivalence_of_iso (BraidedCategory.tensorLeftIsoTensorRight (G.S k))
  have : F.Additive := additiveLeft F
  let e := (((G.rep (n-k) E).trans (Functor.FullyFaithful.ofFullyFaithful F).homEquiv).trans
    (Iso.homCongr (sphereShift G n k).symm (Iso.refl (F.obj E)))).trans (G.rep n (F.obj E)).symm
  have he (a) : G.rep n (F.obj E) (e a) =
      (sphereShift G n k).hom ≫ F.map (G.rep (n-k) E a) := by
    refine ((G.rep n _).apply_symm_apply _).trans ?_
    exact congrArg ((sphereShift G n k).hom ≫ ·) (Category.comp_id _)
  refine ⟨⟨e,?_⟩,he⟩
  intro a b
  change e (a+b) = e a + e b
  apply (G.rep n (F.obj E)).injective
  rw [rep_add G n,he,he,he,rep_add G,F.map_add,Preadditive.comp_add]
end Assembly

section
variable [ModelCategory C] [MonoidalCategory C] [SymmetricCategory C]
  [(cofibrantObjects C).IsMonoidal] [MonoidalCategory H] [SymmetricCategory H]
  [D.Braided] {B : Presentation} {W : MU B} (R : System W)
  (G : Grading) (E : H) (n : ℤ)
  (l : ∀ a : Exp, E ⊗ G.S (degree a) ⟶ E ⊗ level W (length a))

def multiples (a : Exp) :
    coefficients G E n a →+ (homology G E n).obj (level W (length a)) :=
  ((G.pi n).map (l a)).hom.comp (shift G E n (degree a)).choose.toAddMonoidHom

def rankWeight {i : ℕ} (a : Allowed i) := weight a.val

def asMono (i k : ℕ) : ThomHomologySpec.Mono i k ≃ Fiber (rankWeight (i := i)) k where
  toFun a := ⟨⟨a.val,a.property.2⟩,a.property.1⟩
  invFun a := ⟨a.val.val,a.property,a.val.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

def column {i : ℕ} (a : Allowed i) :
    coefficients G E n a.val →+ (homology G E n).obj (level W i) :=
  ((homology G E n).map (R.push a.property)).hom.comp (multiples G E n l a.val)

open scoped TensorProduct in
def RankLayers (t : Tables W.A) (i : ℕ) (hi : 0 < i) : Prop :=
  ∃ F : ℕ → AddSubgroup ((homology G E n).obj (level W i)),
    Monotone F ∧ F 0 = ⊥ ∧ (∀ y, ∃ k, y ∈ F k) ∧
    ∃ p : ∀ k, F (k+1) →+ ThomHomologySpec.B W.A i k ⊗[ℤ] coeff G E n k,
      (∀ k (y : F (k+1)), p k y = 0 ↔ y.val ∈ F k) ∧
      ∀ k (a : ThomHomologySpec.Mono i k),
        let j := ((asMono i k) a).val
        ∃ s : ∀ x, column R G E n l j x ∈ F (k+1),
          ∃ e : coefficients G E n a.val ≃+ coeff G E n k,
            ∀ x, p k ⟨column R G E n l j x,s x⟩ = t i k hi a ⊗ₜ[ℤ] e x

theorem finiteRank (t : Tables W.A) (i : ℕ) (hi : 0 < i) (h : RankLayers R G E n l t i hi) :
    Function.Bijective (assembleRank R G E n (multiples G E n l) i) := by
  obtain ⟨F,mono,empty,exhaust,p,ker,hcol⟩ := h
  let w := rankWeight (i := i)
  let v := fun k => ↥(ThomHomologySpec.B W.A i k)
  let : ∀ k, Module ℤ (v k) := fun k => inferInstanceAs (Module ℤ (ThomHomologySpec.B W.A i k))
  let basis := fun k => (t i k hi).reindex (asMono i k)
  apply bijectiveOfColumns w v (coeff G E n) (column R G E n l) F mono empty exhaust basis p ker
    (fun k j => (hcol k ((asMono i k).symm j)).choose)
  intro k j
  unfold basis
  rw [Module.Basis.reindex_apply]
  exact (hcol k ((asMono i k).symm j)).choose_spec

theorem basisOfRanks (t : Tables W.A) (r : MonObj E)
    (z : ∀ a, OrientedBasisSpec.pi G (E ⊗ W.M) (degree a))
    (hl : ∀ a, l a ≫ E ◁ W.a (length a) = OrientedBasisSpec.extend (G := G) r (z a))
    (h : ∀ i hi, RankLayers R G E n l t i hi) :
    BasisAt (G := G) r degree W.M z n := by
  have hb := stableBijective R G E n (multiples G E n l)
    (fun i hi => finiteRank R G E n l t i hi (h i hi))
  refine ⟨AddEquiv.ofBijective _ hb,fun a x => ?_⟩
  rw [AddEquiv.ofBijective_apply]
  erw [stable_of G E n (multiples G E n l) (fun _ _ => Classical.propDecidable _) a x]
  change G.rep n _ ((G.pi n).map (E ◁ W.a (length a))
    ((G.pi n).map (l a) ((shift G E n (degree a)).choose x))) = _
  rw [G.natural,G.natural,Category.assoc,hl,(shift G E n (degree a)).choose_spec]
  simp only [sphereShift,Iso.trans_hom,eqToIso.hom,Category.assoc]
end

section
variable [ModelCategory C] [MonoidalCategory C] [SymmetricCategory C]
  [(cofibrantObjects C).IsMonoidal] [MonoidalCategory H] [SymmetricCategory H]
  [D.Braided] {B : Presentation} {W : MU B} {G : Grading}
  {T : Charts B G W} (S : StageSystem T) {E : H} {r : MonObj E}
  {x : Q.obj (W.g 1).F.obj ⟶ E}
  {b : ∀ i, OrientedBasisSpec.pi G (E ⊗ X T) (OrientedBasisSpec.d i)}

/-- The rank telescope, integral tables and projective lifts can be chosen
simultaneously. The last implication isolates the finite-rank comparison. -/
theorem reduction (hB : B.coherent) (hx : Normalized T r x) (hb : DualPowers T r x b)
    (hs : Supported S b) (z : ∀ a, OrientedBasisSpec.pi G (E ⊗ W.M) (degree a))
    (hz : Words (G := G) r W (fun j => lower T (reduce T ≫ W.a 1) (j+1) (b (j+2))) z) :
    ∃ (R : System W) (t : Tables W.A) (c : _)
      (l : ∀ a : Exp, E ⊗ G.S (degree a) ⟶ E ⊗ level W (length a)),
      Positive c ∧ generators W.A W.R W.coord c t ∧ blocks W.A W.R t ∧
      (∀ i hi, layers W.A i hi t) ∧
      (∃ e g, fiberClass W.A W.R W.coord t e g ∧ presentation W.A W.R t W.maps e g) ∧
      (∀ a, ∃ (A P : H) (f : A ⟶ level W (length a)) (p : A ⟶ P)
        (y : G.S (degree a) ⟶ E ⊗ A),
        Source S a (length a) A P f p ∧
        IsIso (act r y ≫ E ◁ p) ∧ l a = act r y ≫ E ◁ f) ∧
      (∀ a, l a ≫ E ◁ W.a (length a) = OrientedBasisSpec.extend (G := G) r (z a)) ∧
      (∀ n, (∀ i hi, RankLayers R G E n l t i hi) → BasisAt (G := G) r degree W.M z n) := by
  obtain ⟨R⟩ := directedUnion W hB
  obtain ⟨_,_,c,hc,ht⟩ := ThomHomology.calculation
  obtain ⟨t,hg,hb',hl⟩ := ht W.A W.R W.red W.blocks W.cmp W.swap W.coord
  choose A P f p y h using Projective.wordSources S hB hx hb hs z hz
  let l := fun a => act r (y a) ≫ E ◁ f a
  have eq (a) : l a ≫ E ◁ W.a (length a) = OrientedBasisSpec.extend (G := G) r (z a) := by
    unfold l
    rw [Category.assoc,← MonoidalCategory.whiskerLeft_comp]
    exact (h a).2.1
  exact ⟨R,t,c,l,hc,hg,hb',fun i hi => (hl i hi).2.2 hi,
    ThomHomology.spectrum W.A W.R W.red W.blocks W.cmp W.swap W.coord c t hc hg hb' W.maps W.stage,
    fun a => ⟨A a,P a,f a,p a,y a,(h a).1,(h a).2.2,rfl⟩,eq,
    fun n => basisOfRanks R G E n l t r z eq⟩
end

section
open OrientedThomContinuitySpec (GeometricColumn ContinuousPlus Plus pointSpace obj ReducedComparison)
variable [ModelCategory C] [MonoidalCategory C] [SymmetricCategory C]
  [(cofibrantObjects C).IsMonoidal] [MonoidalCategory H] [SymmetricCategory H]
  [D.Braided] {B : Presentation} {W : MU B} (R : System W)
  (G : Grading) (E : H)
  (l : ∀ a : Exp, E ⊗ G.S (degree a) ⟶ E ⊗ level W (length a))

/-- Reindex the padded columns by weight so the entire layer uses one
coefficient group. This also includes the empty word in weight zero. -/
def weightColumn (i : ℕ) (n : ℤ) (k : ℕ) (a : ThomHomologySpec.Mono i k) :
    coeff G E n k →+ OrientedBasisSpec.pi G (E ⊗ level W i) n := by
  rcases a with ⟨a,rfl,h⟩
  exact column R G E n l ⟨a,h⟩

/-- The scalar extension at the word's original rank followed by padding
is the scalar extension along the composite used in geometric realization. -/
lemma weightColumn_eq {i : ℕ} (n : ℤ) (a : Exp) (h : length a ≤ i)
    {A : H} (r : MonObj E) (y : G.S (degree a) ⟶ E ⊗ A)
    (f : A ⟶ level W (length a)) (hl : l a = act r y ≫ E ◁ f) :
    weightColumn R G E l i n (weight a) ⟨a,rfl,h⟩ =
      ((G.pi n).map (act r y ≫ E ◁ f ≫ E ◁ R.push h)).hom.comp
        (shift G E n (degree a)).choose.toAddMonoidHom := by
  rw [← Category.assoc,← hl,Functor.map_comp]
  rfl

/-- The filtration of the positive rank Thom space is taken modulo the
constant summand. Cells in dimension 2(i+k) have coefficient degree n-2k. -/
theorem layersOfColumns (t : Tables W.A) (i : ℕ) (hi : 0 < i)
    (U : Homology.Theory.{0}) (hc : ContinuousPlus U)
    (coeffs : ∀ (j : ℤ) (p : Plus pointSpace),
      Nonempty (U.H j (obj p) ≃+ OrientedBasisSpec.pi G E j))
    (b : Plus (ThomHomologySpec.T W.A i))
    (q : ∀ n, U.H (OrientedThomContinuitySpec.shift i n) (obj b) →+
      OrientedBasisSpec.pi G (E ⊗ level W i) n)
    (hr : ReducedComparison W.A i U (fun n => OrientedBasisSpec.pi G (E ⊗ level W i) n) q)
    (h : ∀ n k a, GeometricColumn W.A i k U
      (fun m => OrientedBasisSpec.pi G (E ⊗ level W i) m) q n (coeff G E n k)
      (weightColumn R G E l i n k a) (t i k hi a))
    (n : ℤ) : RankLayers R G E n l t i hi := by
  let p : Plus pointSpace := Incidence.pointObj
  have e (m : ℤ) (k : ℕ) : Nonempty (coeff G E m k ≃+
      U.H (OrientedThomContinuitySpec.shift i m - deg i k) (obj p)) := by
    rw [show OrientedThomContinuitySpec.shift i m - deg i k = m - d k by
      unfold OrientedThomContinuitySpec.shift deg OrientedBasisSpec.d
      omega]
    exact ⟨(coeffs _ p).some.symm⟩
  obtain ⟨F,mono,empty,exhaust,proj,ker,top⟩ :=
    OrientedThomFiltration.calculation W.A t i hi U hc
      (fun m => OrientedBasisSpec.pi G (E ⊗ level W i) m) b q hr
      (coeff G E) p e (weightColumn R G E l i) h n
  refine ⟨F,mono,empty,exhaust,proj,ker,?_⟩
  rintro k ⟨a,rfl,ha⟩
  exact top (weight a) ⟨a,rfl,ha⟩

end

end Ranks

/-- The monomials in the shifted positive dual classes give a basis in
every total degree. First exhaust each positive rank by Schubert skeleta,
then pass along the even levels of the spectrum. -/
theorem calculation : OrientedThomBasisSpec.calculation := by
  intro _ _ _ _ _ _ _ B G W T hB E r comm x hx S b hs hb _
  dsimp only
  intro z hz
  obtain ⟨R,t,c,l,hc,hg,hm,_,hp,src,_,finish⟩ := Ranks.reduction S hB hx hb hs z hz
  obtain ⟨U,hU,cont,coeffs⟩ := OrientedThomContinuity.calculation B G hB E
  intro n
  apply finish n
  intro i hi
  obtain ⟨a,q,hr,realize⟩ :=
    OrientedThomRealization.calculation B G W T hB E r comm S t c hc hg hm hp U hU i hi
  refine Ranks.layersOfColumns R G E l t i hi U cont coeffs a q hr ?_ n
  rintro m k ⟨w,rfl,hw⟩
  obtain ⟨A,P,f,p,y,tree,iso,hl⟩ := src w
  rw [Ranks.weightColumn_eq R G E l m w hw r y f hl]
  exact realize (weight w) ⟨w,rfl,hw⟩ m A P f p tree y iso
    (R.push hw) (R.canonical hw) (Ranks.shift G E m (degree w)).choose

end IndexGeometry.TOP05.OrientedThomBasis
