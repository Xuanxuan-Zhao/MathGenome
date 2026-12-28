import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.BFiniteModel
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Common.CellComparison
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.Algebra.Homology.Refinements

noncomputable section
open CategoryTheory HomologicalComplex P202.Cellular JointTopology.CellComparison
open CategoryTheory.Limits CategoryTheory.Preadditive
universe u v w
namespace JointTopology.BFiniteModel
set_option backward.isDefEq.respectTransparency false
variable {R : Type u} [CommRing R]

section Splitting
variable (K : CochainComplex (ModuleCat.{v} R) ℕ)
  [hp : ∀ n, Projective (K.homology n)]

private def rep (n : ℕ) := Projective.factorThru (𝟙 _) (K.homologyπ n)

@[reassoc (attr := simp)]
private lemma rep_π (n : ℕ) : rep K n ≫ K.homologyπ n = 𝟙 _ :=
  Projective.factorThru_comp _ _

private lemma liftBoundary (n : ℕ) [Projective (K.cycles (n+1))] :
    ∃ b : K.cycles (n+1) ⟶ K.X n, b ≫ K.toCycles n (n+1) =
      𝟙 _ - K.homologyπ (n+1) ≫ rep K (n+1) := by
  let q := 𝟙 _ - K.homologyπ (n+1) ≫ rep K (n+1)
  obtain ⟨A,p,ep,x,h⟩ :=
    (K.comp_homologyπ_eq_zero_iff_up_to_refinements n (n+1) (by simp) q).mp
      (by simp [q, sub_comp])
  refine ⟨Projective.factorThru (𝟙 _) p ≫ x, ?_⟩
  rw [Category.assoc, ← h, Projective.factorThru_comp_assoc, Category.id_comp]

private lemma retractCycles (n : ℕ) [Projective (K.cycles (n+1))] :
    ∃ r : K.X n ⟶ K.cycles n, ∃ b : K.cycles (n+1) ⟶ K.X n,
      K.iCycles n ≫ r = 𝟙 _ ∧ r ≫ K.iCycles n = 𝟙 _ - K.toCycles n (n+1) ≫ b ∧
      b ≫ K.d n (n+1) = K.iCycles (n+1) - K.homologyπ (n+1) ≫ rep K (n+1) ≫ K.iCycles (n+1) := by
  obtain ⟨b,hb⟩ := liftBoundary K n
  let t := 𝟙 _ - K.toCycles n (n+1) ≫ b
  have ht : t ≫ K.d n (n+1) = 0 := by
    unfold t
    rw [sub_comp, Category.id_comp, Category.assoc, ← K.toCycles_i n (n+1),
      ← Category.assoc b, hb]
    simp [sub_comp, comp_sub]
  refine ⟨K.liftCycles t (n+1) (by simp) ht, b, ?_, by rw [liftCycles_i], ?_⟩
  have hz : K.iCycles n ≫ K.toCycles n (n+1) = 0 := by
    simp [← cancel_mono (K.iCycles (n+1))]
  rw [← cancel_mono (K.iCycles n), Category.assoc, liftCycles_i]
  simp [t, comp_sub, ← Category.assoc, hz]
  rw [← K.toCycles_i n (n+1), ← Category.assoc, hb, sub_comp, Category.id_comp, Category.assoc]

private lemma projCycles [∀ n, Projective (K.X n)]
    (N : ℕ) (top : ∀ n, N ≤ n → Subsingleton (K.X n)) (n : ℕ) :
    Projective (K.cycles n) := by
  by_cases hn : N ≤ n
  · have := top n hn
    have z : 𝟙 (K.cycles n) = 0 := by
      rw [← cancel_mono (K.iCycles n)]
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      exact Subsingleton.elim _ _
    constructor
    intro A B f e he
    exact ⟨0, by rw [zero_comp, ← Category.id_comp f, z, zero_comp]⟩
  · have := projCycles N top (n+1)
    obtain ⟨r,b,hr,_⟩ := retractCycles K n
    constructor
    intro A B f e he
    exact ⟨K.iCycles n ≫ Projective.factorThru (r ≫ f) e, by
      rw [Category.assoc, Projective.factorThru_comp, ← Category.assoc, hr, Category.id_comp]⟩
termination_by N - n

theorem split [∀ n, Projective (K.X n)]
    (N : ℕ) (top : ∀ n, N ≤ n → Subsingleton (K.X n)) :
    Nonempty (HomotopyEquiv K (graded R K)) := by
  have : ∀ n, Projective (K.cycles n) := projCycles K N top
  choose r b hr hi hb using fun n => retractCycles K n
  have dr (n : ℕ) : K.d n (n+1) ≫ r (n+1) = K.toCycles n (n+1) := by
    rw [← K.toCycles_i n (n+1), Category.assoc, hr, Category.comp_id]
  let f : K ⟶ graded R K :=
    { f := fun n => r n ≫ K.homologyπ n
      comm' := by
        intro i j h
        change i+1 = j at h
        subst j
        change _ ≫ (0 : K.homology i ⟶ K.homology (i+1)) = _
        rw [comp_zero, ← Category.assoc, dr, toCycles_comp_homologyπ] }
  let g : graded R K ⟶ K :=
    { f := fun n => rep K n ≫ K.iCycles n
      comm' := by intros; simp [graded] }
  refine ⟨⟨f,g,Homotopy.symm ?_,Homotopy.ofEq ?_⟩⟩
  · let h : ∀ i j, K.X i ⟶ K.X j := fun i j =>
      if e : j+1 = i then (K.XIsoOfEq e.symm).hom ≫ r (j+1) ≫ b j else 0
    have hs (j : ℕ) : h (j+1) j = r (j+1) ≫ b j := by simp [h]
    refine ⟨h, fun i j hij => dite_eq_right hij, fun n => ?_⟩
    rw [dNext_eq h (show (ComplexShape.up ℕ).Rel n (n+1) from rfl), hs,
      ← Category.assoc, dr, id_f, comp_f]
    change 𝟙 _ = _ + _ + (r n ≫ K.homologyπ n) ≫ rep K n ≫ K.iCycles n
    rw [Category.assoc]
    have eq := (sub_eq_iff_eq_add'.mp (hi n).symm)
    cases n with
    | zero =>
      rw [prevD_eq_zero h _ (by simp), add_zero]
      have z : K.homologyπ 0 ≫ rep K 0 = 𝟙 _ := by
        rw [← cancel_mono (K.homologyπ 0)]
        simp
      rw [← Category.assoc (K.homologyπ 0), z, Category.id_comp]
      exact eq
    | succ n =>
      rw [prevD_eq h (show (ComplexShape.up ℕ).Rel n (n+1) from rfl), hs,
        Category.assoc (r (n+1)) (b n), hb, comp_sub, add_assoc, sub_add_cancel]
      exact eq
  · apply HomologicalComplex.Hom.ext
    funext n
    change (rep K n ≫ K.iCycles n) ≫ r n ≫ K.homologyπ n = 𝟙 _
    rw [Category.assoc, ← Category.assoc (K.iCycles n), hr, Category.id_comp, rep_π]

end Splitting

def dualEquiv {c : ComplexShape ℕ} {K L : HomologicalComplex (ModuleCat.{v} R) c}
    (e : HomotopyEquiv K L) :
    HomotopyEquiv (((dual R).mapHomologicalComplex _).obj K.op)
      (((dual R).mapHomologicalComplex _).obj L.op) := by
  apply (dual R).mapHomotopyEquiv
  exact ⟨(opFunctor _ c).map e.inv.op, (opFunctor _ c).map e.hom.op,
    e.homotopyHomInvId.op, e.homotopyInvHomId.op⟩

def bidual (K : ChainComplex (ModuleCat.{max u w} R) ℕ)
    [∀ n, Module.Free R (K.X n)] [∀ n, Module.Finite R (K.X n)] :
    K ≅ back R (co R K) :=
  Hom.isoOfComponents (fun n => (Module.evalEquiv R (K.X n)).toModuleIso)
    (by intro i j h; rfl)

lemma summand (H : ℕ → ModuleCat.{v} R)
    [Module.Free R (DirectSum ℕ fun i => ↥(H i))] (n : ℕ) : Projective (H n) := by
  have : Module.Projective R (H n) := Module.Projective.of_split
    (DirectSum.lof R ℕ (fun i => ↥(H i)) n)
    (DirectSum.component R ℕ (fun i => ↥(H i)) n)
    (DirectSum.component_comp_lof_same R n)
  infer_instance

lemma baseFree (R : Type u) [CommRing R] (M : ModuleCat.{w} ℤ)
    [Module.Free ℤ M] [Module.Finite ℤ M] :
    Module.Free R ((extend R).obj M) ∧ Module.Finite R ((extend R).obj M) := by
  let b := (Module.Free.chooseBasis ℤ M).baseChange R
  exact ⟨Module.Free.of_basis b, Module.Finite.of_basis b⟩

lemma dualProj (M : ModuleCat.{v} R) [Module.Free R M] [Module.Finite R M] :
    Projective ((dual R).obj (.op M)) := by
  change Projective (ModuleCat.of R (Module.Dual R M))
  infer_instance

lemma dualZero (R : Type u) [CommRing R] (M : ModuleCat.{w} ℤ) [Subsingleton M] :
    Subsingleton ((dual R).obj (.op ((extend R).obj M))) := by
  change Subsingleton (Module.Dual R (TensorProduct ℤ R M))
  infer_instance

lemma algebraic (C S : ChainComplex (ModuleCat.{w} ℤ) ℕ)
    (e : HomotopyEquiv C S)
    (fin : ∀ n, Module.Free ℤ (C.X n) ∧ Module.Finite ℤ (C.X n))
    (N : ℕ) (top : ∀ n, N ≤ n → Subsingleton (C.X n))
    (R : Type u) [CommRing R] :
    Nonempty (HomotopyEquiv (base R C) (base R S)) ∧
    Nonempty (HomotopyEquiv (co R (base R C)) (co R (base R S))) ∧
    (Module.Free R (DirectSum ℕ fun i => ↥((co R (base R S)).homology i)) →
      Nonempty (HomotopyEquiv (co R (base R C)) (graded R (co R (base R S)))) ∧
      Nonempty (HomotopyEquiv (base R C) (back R (graded R (co R (base R S))))) ) := by
  let t := (extend R).mapHomotopyEquiv e
  let d := dualEquiv t
  refine ⟨⟨t⟩,⟨d⟩,fun free => ?_⟩
  let K := base R C
  let L := co R K
  let T := co R (base R S)
  have bf (n : ℕ) : Module.Free R (K.X n) ∧ Module.Finite R (K.X n) := by
    obtain ⟨a,b⟩ := fin n
    exact baseFree R (C.X n)
  have kf : ∀ n, Module.Free R (K.X n) := fun n => (bf n).1
  have km : ∀ n, Module.Finite R (K.X n) := fun n => (bf n).2
  have lp : ∀ n, Projective (L.X n) := fun n => dualProj (K.X n)
  have lh : ∀ n, Projective (L.homology n) := fun n =>
    Projective.of_iso (d.toHomologyIso n).symm (summand (fun i => T.homology i) n)
  have bound (n : ℕ) (hn : N ≤ n) : Subsingleton (L.X n) := by
    have := top n hn
    exact dualZero R (C.X n)
  obtain ⟨s⟩ := split L N bound
  let g : graded R L ≅ graded R T :=
    Hom.isoOfComponents (fun i => d.toHomologyIso i) (by intros; simp [graded])
  let a := s.trans (HomotopyEquiv.ofIso g)
  exact ⟨⟨a⟩, ⟨(HomotopyEquiv.ofIso (bidual K)).trans (dualEquiv a)⟩⟩

open JointTopology.CellQuotients P202Specs.CellularChains
variable (X : Type w) [TopologicalSpace X] [CWStructure X]

def trivialAction : CellComparison.Action Unit (empty X) where
  act _ := CellularMap.id X
  one _ := rfl
  mul _ _ _ := rfl
  stable _ _ hx := hx
  perm _ _ := Equiv.refl _
  transport _ _ _ _ := rfl
  free _ _ _ _ := Subsingleton.elim _ _

lemma basisIso (n : ℕ) :
    Nonempty ((cellular X).X n ≃ₗ[ℤ] (Index (empty X) n →₀ ℤ)) := by
  obtain ⟨_,⟨d⟩,e,_⟩ := CellChains.columns ℤ ℤ (empty X) n
  exact ⟨e.trans (Finsupp.mapRange.linearEquiv d.symm)⟩

variable [Finite (Σ n, Cell X n)]

lemma finiteCells (n : ℕ) :
    Module.Free ℤ ((cellular X).X n) ∧ Module.Finite ℤ ((cellular X).X n) := by
  have : Finite (Cell X n) := Finite.of_injective (Sigma.mk n) sigma_mk_injective
  obtain ⟨e⟩ := basisIso X n
  exact ⟨Module.Free.of_equiv e.symm, Module.Finite.equiv e.symm⟩

lemma boundCells : ∃ N, ∀ n : ℕ, N ≤ n → Subsingleton ((cellular X).X n) := by
  obtain ⟨m,hm⟩ := Finite.exists_le (fun c : Σ n, Cell X n => c.1)
  refine ⟨m+1, fun n hn => ?_⟩
  have : IsEmpty (Index (empty X) n) :=
    ⟨fun c => (Nat.not_le_of_lt hn) (hm ⟨n,c.val⟩)⟩
  obtain ⟨e⟩ := basisIso X n
  exact e.injective.subsingleton

theorem model : Expected.model.{u,w} := by
  intro X _ _ _
  obtain ⟨p⟩ := (existsComparison (trivialAction X)).1
  obtain ⟨N,h⟩ := boundCells X
  refine ⟨⟨p.e⟩, finiteCells X, ⟨N,h⟩, fun R _ => ?_⟩
  obtain ⟨t,d,s⟩ := algebraic (cellular X) (singular X) p.e (finiteCells X) N h R
  exact ⟨t,d,fun free _ => s free⟩

open P202Specs.SingularChains P202Specs.RelativeSingularChains

/-- The empty-relative presentation used for the comparison has the usual
absolute singular chains as its canonical representatives. -/
def absoluteIso : complex ℤ ℤ (TopCat.of X) ≅ singular X := by
  let P := CellChains.total (empty X)
  have z : inclusion (chainFunctor ℤ ℤ) P = 0 := by
    apply HomologicalComplex.Hom.ext
    funext n
    have emp : IsEmpty (Simplex P.sub n) := by
      constructor
      intro s
      let x := simplexEquiv P.sub n s (Convexity.StdSimplex.single (0 : Fin (n+1)))
      have hx : x.val ∈ (empty X).carrier := x.property
      simp [Subcomplex.carrier, empty] at hx
    have sub : Subsingleton ((complex ℤ ℤ P.sub).X n) :=
      inferInstanceAs (Subsingleton (Simplex P.sub n →₀ ℤ))
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    rw [Subsingleton.elim x 0, map_zero, map_zero]
  exact ⟨projection (chainFunctor ℤ ℤ) P, cokernel.desc _ (𝟙 _) (by rw [Category.comp_id, z]),
    cokernel.π_desc _ _ _, by
      apply (cancel_epi (projection (chainFunctor ℤ ℤ) P)).mp
      unfold projection
      rw [← Category.assoc, cokernel.π_desc, Category.id_comp, Category.comp_id]⟩

end JointTopology.BFiniteModel
