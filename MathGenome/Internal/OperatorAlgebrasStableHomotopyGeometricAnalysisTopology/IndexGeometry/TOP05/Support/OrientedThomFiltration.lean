import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.OrientedThomFiltration
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.Incidence
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.ThomHomology
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.Cellular
import Mathlib.LinearAlgebra.TensorProduct.Basis
noncomputable section
open CategoryTheory JointGeometry.Spectra.Specs
open scoped Classical
namespace IndexGeometry.TOP05.OrientedThomFiltration
open ThomSpectra ThomHomologySpec
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option linter.unusedSectionVars false
open P202.Cellular P202.Homology P202Specs.SingularChains P202Specs.CellularChains
  P202Specs.CellularComparison P202.Homology.CellularComparison IncidenceSpec Incidence
open scoped TensorProduct
open private cellIso from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.Incidence

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
  [CWStructure X] [CWStructure Y] {s : ℕ}

/-- Absence of the adjacent cells identifies the relative group with
ordinary homology, even when the space has higher cells. -/
structure Gap (X : Type) [TopologicalSpace X] [CWStructure X] (s : ℕ) : Prop where
  projection : IsIso (skeletalProjection X ℤ ℤ s)
  inclusion : IsIso ((homologyFunctor ℤ ℤ (s : ℤ)).map (skeletonToSpace X (s+1)))

lemma Gap.ofEven (h : ∀ j, IsEmpty (Cell X (2*j+1))) (k : ℕ) (hk : 0 < k) :
    Gap X (2*k) := by
  refine ⟨?_,ThomHomology.includeIso X _ (h k)⟩
  rw [show 2*k = 2*(k-1)+1+1 by omega]
  exact ThomHomology.projectIso X _ (h _)

def ordinary (h : Gap X s) :
    chainGroup X ℤ ℤ s ≅ HZ (TopCat.of X) s :=
  letI := h.projection
  letI := h.inclusion
  (asIso (skeletalProjection X ℤ ℤ s)).symm ≪≫
    asIso ((homologyFunctor ℤ ℤ (s : ℤ)).map (skeletonToSpace X (s+1)))

lemma ordinary_natural (h : Gap X s) (k : Gap Y s) (f : CellularMap X Y) :
    cellularDegreeMap ℤ ℤ f s ≫ (ordinary k).hom =
      (ordinary h).hom ≫ (homologyFunctor ℤ ℤ (s : ℤ)).map (TopCat.ofHom f.map) := by
  let := h.projection
  let := k.projection
  apply (cancel_epi (skeletalProjection X ℤ ℤ s)).mp
  rw [← Category.assoc,projection_natural,Category.assoc]
  simp only [ordinary,Iso.trans_hom,Iso.symm_hom,asIso_inv,asIso_hom,IsIso.hom_inv_id_assoc,
    Category.assoc, ← Functor.map_comp]
  rfl

section
variable {B F : FinCW.{0}} (G : Geometry B) (K : Geometry F)
  (U : Homology.Theory.{0}) (h : Gap B.X s) (k : Gap F.X s)

def integral (h : Gap B.X s) : term B s ≅ HZ (TopCat.of B.X) s :=
  cellIso B s ≪≫ ordinary h

lemma integral_natural (f : CellularMap B.X F.X) :
    (cellMap (B := B) (F := F) f).f s ≫ (integral k).hom =
      (integral h).hom ≫ (homologyFunctor ℤ ℤ (s : ℤ)).map (TopCat.ofHom f.map) := by
  have e : (cellMap (B := B) (F := F) f).f s =
      (cellIso B s).hom ≫ cellularDegreeMap ℤ ℤ f s ≫ (cellIso F s).inv :=
    HomologicalComplex.extendMap_f (cellularChainMap ℤ ℤ f) (degreeEmbedding 0)
      (i := s) (show (0 : ℤ) + s = s from zero_add _)
  rw [e]
  simp only [integral,Iso.trans_hom,Category.assoc,Iso.inv_hom_id_assoc,ordinary_natural h k f]

variable (n t : ℤ) (hn : n = s+t)

def tensorRight {M N : Type} [AddCommGroup M] [AddCommGroup N] [Module ℤ M] [Module ℤ N]
    (e : M ≃ₗ[ℤ] N) (P : Type) [AddCommGroup P] : M ⊗[ℤ] P ≃+ N ⊗[ℤ] P :=
  ⟨(e.rTensor P).toEquiv,fun x y => map_add (e.rTensor P) x y⟩

def comparison (h : Gap B.X s) (n t : ℤ) (hn : n = s+t) :
    U.H n (G.L s).obj ≃+ HZ (TopCat.of B.X) s ⊗[ℤ] U.H t star :=
  (hoColumn G (fun _ => 1) U s n t hn).trans
    (tensorRight (integral h).toLinearEquiv (U.H t star))

lemma comparison_natural {f : CellularMap B.X F.X} (m : Induced G K f)
    (x : U.H n (G.L s).obj) :
    comparison K U k n t hn (push U n (G.L s).obj (K.L s).obj (m.l s) x) =
      ((homologyFunctor ℤ ℤ (s : ℤ)).map (TopCat.ofHom f.map)).hom.rTensor (U.H t star)
        (comparison G U h n t hn x) := by
  unfold comparison
  rw [AddEquiv.trans_apply,hoMap G K _ U m (mapDegrees G K m),AddEquiv.trans_apply]
  generalize hoColumn G (fun _ => 1) U s n t hn x = y
  change term B s ⊗[ℤ] U.H t star at y
  induction y using TensorProduct.inductionOn with
  | add a b ha hb => rw [map_add,map_add,map_add,map_add,ha,hb]
  | tmul a b =>
    rw [LinearMap.rTensor_tmul]
    change (integral k).toLinearEquiv.rTensor (U.H t star) (cellularM (B := B) (F := F) f s a ⊗ₜ[ℤ] b) =
      ((homologyFunctor ℤ ℤ (s : ℤ)).map (TopCat.ofHom f.map)).hom.rTensor (U.H t star)
        ((integral h).toLinearEquiv.rTensor (U.H t star) (a ⊗ₜ[ℤ] b))
    rw [LinearEquiv.rTensor_tmul,LinearEquiv.rTensor_tmul,LinearMap.rTensor_tmul]
    exact congrArg (fun z => z ⊗ₜ[ℤ] b) (ConcreteCategory.congr_hom (integral_natural h k f) a)


open ThomLevels ThomLevels.CellAssembly JointTopology.Bundles.Grass JointTopology.Bundles
open P202.Topology P202.Homology.CellLocalization

lemma finiteLabels (r m : ℕ) :
    Finite {a : Charts.Index r // Schubert.dim ℂ a ≤ m} := by
  have bound (a : {a : Charts.Index r // Schubert.dim ℂ a ≤ m}) (i : Fin r) :
      a.val i < m+r := by
    have h := a.property
    rw [Schubert.dim,Complex.finrank_real_complex] at h
    have e : a.val i - i.val ≤ ∑ j, (a.val j - j.val) :=
      Finset.single_le_sum (f := fun j => a.val j - j.val) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ i)
    omega
  apply Finite.of_injective (fun a i => (⟨_,bound a i⟩ : Fin (m+r)))
  intro a b h
  exact Subtype.ext (by ext i; exact congrArg Fin.val (congrFun h i))

/-- The same Schubert structure works in every degree. -/
lemma finiteThom (A : Utower) (r : ℕ) :
    ∃ w : CWStructure (A.level r), letI := w
      (0 < r → Subsingleton (Cell (A.level r) 0)) ∧
      (∀ m, Finite (Cell (A.level r) m)) ∧
      (∀ m, Cell (A.level r) m → m = 0 ∨ ∃ k, m = deg r k) := by
  let M := Grassmann.Tower.models ℂ r
  let := M.cw
  obtain ⟨w,hw⟩ := ThomHomology.schubertAtlas A r
  let := w
  have dim (j : Idx (Plane ℂ r ⊤)) :
      BaseStage.deg (Plane ℂ r ⊤) ℂ r (some j) = Schubert.dim ℂ (M.label j) + 2*r := by
    rw [BaseStage.deg,fiberDim,Complex.finrank_real_complex,M.dimension]
  refine ⟨w,?_,?_,?_⟩
  · intro hr
    obtain ⟨tag,inj,e⟩ := hw 0
    have nil (c) : tag c = none := by
      cases eq : tag c with
      | none => rfl
      | some j =>
        have d := e c
        rw [eq,dim] at d
        omega
    exact ⟨fun c d => inj ((nil c).trans (nil d).symm)⟩
  · intro m
    obtain ⟨tag,inj,e⟩ := hw m
    let := finiteLabels r m
    have small (c) : ∃ a : Option {a : Charts.Index r // Schubert.dim ℂ a ≤ m},
        a.map Subtype.val = (tag c).map M.label := by
      cases h : tag c with
      | none => exact ⟨none,rfl⟩
      | some j =>
        have b := e c
        rw [h,dim] at b
        exact ⟨some ⟨M.label j,by omega⟩,rfl⟩
    choose a ha using small
    apply Finite.of_injective a
    intro c d eq
    apply inj
    apply Option.map_injective M.label.injective
    rw [← ha,← ha,eq]
  · intro m c
    obtain ⟨tag,_,e⟩ := hw m
    have h := e c
    cases ht : tag c with
    | none => exact Or.inl (by rw [ht] at h; exact h.symm)
    | some j =>
      rw [ht,dim,Schubert.dim,Complex.finrank_real_complex] at h
      exact Or.inr ⟨∑ i, (M.label j i - i.val),by unfold deg; omega⟩

open KTheoryFoundations.RelativeObstructionStages
open private subcomplex_skeleton from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.RelativeObstructionStages

structure Truncation (X : Type) [TopologicalSpace X] [CWStructure X] (m : ℕ) where
  cw : CWStructure ↥(skeletonLT X m)
  fin : letI := cw; Finite (Σ j, Cell ↥(skeletonLT X m) j)
  compat : letI := cw; ∀ j, skeletonLT ↥(skeletonLT X m) j =
    (Subtype.val : ↥(skeletonLT X m) → X) ⁻¹' skeletonLT X j
  cells : letI := cw; ∀ j, Cell ↥(skeletonLT X m) j → Cell X j

theorem truncate (finite : ∀ j, Finite (Cell X j)) (m : ℕ) :
    Nonempty (Truncation X m) := by
  suffices ∀ V : Set X, V = skeletonLT X m →
      ∃ w : CWStructure ↥V, letI := w
        Finite (Σ j, Cell ↥V j) ∧
        (∀ j, skeletonLT ↥V j = (Subtype.val : ↥V → X) ⁻¹' skeletonLT X j) ∧
        (∀ j, Nonempty (Cell ↥V j → Cell X j)) by
    obtain ⟨w,h,c,e⟩ := this _ rfl
    exact ⟨w,h,c,fun j => (e j).some⟩
  intro V hv
  let D := skeletalSubcomplex X m
  have e : V = D.carrier := hv.trans (skeletalSubcomplex_carrier X m).symm
  subst e
  let := subcomplexCWStructure D
  refine ⟨subcomplexCWStructure D,?_,subcomplex_skeleton D,fun j => ⟨fun c => (show D.cells j from c).val⟩⟩
  let : ∀ j : Fin m, Finite (Cell X j.val) := fun j => finite _
  let a : (Σ j, D.cells j) → (Σ j : Fin m, Cell X j.val) :=
    fun c => ⟨⟨c.1,c.2.property⟩,c.2.val⟩
  apply Finite.of_injective a
  rintro ⟨j,c⟩ ⟨k,d⟩ eq
  have e : j = k := congrArg (fun z => z.1.val) eq
  subst k
  exact congrArg (Sigma.mk j) (Subtype.ext (eq_of_heq (Sigma.mk.inj eq).2))

variable (P : Truncation X (s+1))

def Truncation.space {m : ℕ} (p : Truncation X m) : IncidenceSpec.FinCW.{0} :=
  { X := ↥(skeletonLT X m), cw := p.cw, fin := p.fin }

def Truncation.inc {m : ℕ} (p : Truncation X m) : CellularMap p.space.X X where
  map := ⟨Subtype.val,continuous_subtype_val⟩
  skeletal j := by
    change Set.MapsTo Subtype.val (skeletonLT p.space.X j) (skeletonLT X j)
    rw [show skeletonLT p.space.X j = _ from p.compat j]
    exact fun _ h => h

lemma Truncation.even {m : ℕ} (p : Truncation X m) (ev : ∀ j, IsEmpty (Cell X (2*j+1))) :
    ∀ j, IsEmpty (Cell p.space.X (2*j+1)) :=
  fun j => ⟨fun c => (ev j).false (p.cells _ c)⟩


lemma Truncation.full {m : ℕ} (p : Truncation X m) :
    ∀ x : p.space.X, x ∈ skeletonLT p.space.X m := by
  rw [show skeletonLT p.space.X m = _ from p.compat m]
  exact fun x => x.property

lemma approximate (P : Truncation X (s+1)) (dim : ∀ x, x ∈ skeletonLT Y (s+1))
    (f : C(Y,X)) :
    ∃ g : CellularMap Y P.space.X, ContinuousMap.Homotopic f (P.inc.map.comp g.map) := by
  obtain ⟨g,hg,⟨H⟩⟩ := P202.Topology.cellularApproximation (skeletalSubcomplex Y 0) f (by
    intro n x h
    have e := h.1
    rw [skeletalSubcomplex_carrier] at e
    simp [skeletonLT] at e)
  have skel (n : ℕ) : Set.MapsTo g (skeletonLT Y n) (skeletonLT X n) := by
    cases n with
    | zero => simp [skeletonLT,Set.MapsTo]
    | succ n => simpa only [skeleton,skeletonLT,Int.ofNat_le,Nat.lt_succ_iff] using hg n
  let q : C(Y,↥(skeletonLT X (s+1))) :=
    ⟨fun y => ⟨g y,skel _ (dim y)⟩,g.continuous.subtype_mk _⟩
  refine ⟨⟨q,?_⟩,⟨H.toHomotopy⟩⟩
  intro n
  rw [show skeletonLT P.space.X n = _ from P.compat n]
  exact fun y h => skel n h

def ambient (P : Truncation X (s+1)) (h : Gap X s) :
    HZ (TopCat.of P.space.X) s ≅ HZ (TopCat.of X) s :=
  letI := h.inclusion
  asIso ((homologyFunctor ℤ ℤ (s : ℤ)).map (skeletonToSpace X (s+1)))

def target (P : Truncation X (s+1)) (U : Homology.Theory.{0}) (h : Gap X s)
    (hp : Gap P.space.X s) (n t : ℤ) (hn : n = s+t) :
    U.H n ((geometry P.space).L s).obj ≃+ HZ (TopCat.of X) s ⊗[ℤ] U.H t star :=
  (comparison (geometry P.space) U hp n t hn).trans
    (tensorRight (ambient P h).toLinearEquiv (U.H t star))

theorem topMap (P : Truncation X (s+1)) (hX : Gap X s) (hp : Gap P.space.X s)
    (dim : ∀ x, x ∈ skeletonLT B.X (s+1)) (f : C(B.X,X)) :
    ∃ (g : CellularMap B.X P.space.X) (m : Induced G (geometry P.space) g),
      ContinuousMap.Homotopic f (P.inc.map.comp g.map) ∧
      ∀ (n t : ℤ) (hn : n = s+t) (x : U.H n (G.L s).obj)
        (a : HZ (TopCat.of B.X) s) (b : U.H t star),
        comparison G U h n t hn x = a ⊗ₜ[ℤ] b →
        target P U hX hp n t hn
          (push U n (G.L s).obj ((geometry P.space).L s).obj (m.l s) x) =
          (homologyFunctor ℤ ℤ (s : ℤ)).map (TopCat.ofHom f) a ⊗ₜ[ℤ] b := by
  obtain ⟨g,⟨H⟩⟩ := approximate P dim f
  obtain ⟨m⟩ := induced G (geometry P.space) g
  refine ⟨g,m,⟨H⟩,?_⟩
  intro n t hn x a b e
  let H' : TopCat.Homotopy (TopCat.ofHom f)
      (TopCat.ofHom g.map ≫ skeletonToSpace X (s+1)) :=
    ⟨H.toContinuousMap,H.map_zero_left,H.map_one_left⟩
  rw [target,AddEquiv.trans_apply,comparison_natural G _ U h hp n t hn m,e,
    LinearMap.rTensor_tmul,(P202.PrismHomotopy.homology ℤ ℤ H' _).1,
    Functor.map_comp,ConcreteCategory.comp_apply]
  rfl

open Cohomology
open scoped unitInterval

abbrev plus (X : Type) [TopologicalSpace X] [CWStructure X] : CW.{0} :=
  ⟨Spaces.plus (TopCat.of X),plusObj X⟩

abbrev extend {A Z : Type} [TopologicalSpace A] [TopologicalSpace Z] (f : C(A,Z)) :=
  TheoriesSpec.plusMap (A := TopCat.of A) (X := TopCat.of Z) f

lemma plus_homotopy {f g : C(X,Y)} (h : ContinuousMap.Homotopic f g) :
    (extend f).hom.HomotopicRel (extend g).hom {(plus X).val.point} := by
  obtain ⟨H⟩ := h
  let e := (Homeomorph.prodSumDistrib : I × (X ⊕ PUnit.{1}) ≃ₜ (I × X) ⊕ (I × PUnit.{1}))
  let k : C(I × (X ⊕ PUnit.{1}), Y ⊕ PUnit.{1}) :=
    ⟨(Sum.elim (fun z => Sum.inl (H z)) (fun z : I × PUnit.{1} => Sum.inr z.2)) ∘ e,
      ((continuous_inl.comp H.continuous).sumElim (continuous_inr.comp continuous_snd)).comp e.continuous⟩
  refine ⟨⟨⟨k,?_,?_⟩,?_⟩⟩
  · rintro (x|x)
    · exact congrArg Sum.inl (H.map_zero_left x)
    · rfl
  · rintro (x|x)
    · exact congrArg Sum.inl (H.map_one_left x)
    · rfl
  · rintro t x rfl
    rfl

def quotient (G : Geometry B) (dim : ∀ x, x ∈ skeletonLT B.X (s+1)) :
    BasedMap (plus B.X).val (G.L s).obj.val :=
  let i : C(B.X, ↥(sk B s)) :=
    ⟨fun x => ⟨x,(IncidenceIntegral.skUpper B s).ge (dim x)⟩,continuous_id.subtype_mk _⟩
  (G.L s).q.comp (extend i)

lemma quotient_natural {f : CellularMap B.X F.X} (m : Induced G K f)
    (dB : ∀ x, x ∈ skeletonLT B.X (s+1)) (dF : ∀ x, x ∈ skeletonLT F.X (s+1))
    (y : U.H n (plus B.X)) :
    push U n (G.L s).obj (K.L s).obj (m.l s)
        (push U n (plus B.X) (G.L s).obj (quotient G dB) y) =
      push U n (plus F.X) (K.L s).obj (quotient K dF)
        (push U n (plus B.X) (plus F.X) (extend f.map) y) := by
  apply pushSq
  rintro (x|⟨⟩)
  · exact m.eqL s ⟨x,(IncidenceIntegral.skUpper B s).ge (dB x)⟩
  · exact ((m.l s).comp (quotient G dB)).point_eq.trans ((quotient K dF).comp (extend f.map)).point_eq.symm


abbrev send (U : Homology.Theory.{0}) (n : ℤ) (f : C(X,Y)) :=
  push U n (plus X) (plus Y) (extend f)

lemma send_comp {Z : Type} [TopologicalSpace Z] [CWStructure Z] (f : C(X,Y)) (g : C(Y,Z))
    (x : U.H n (plus X)) :
    send U n (g.comp f) x = send U n g (send U n f x) := by
  have e : extend (g.comp f) = (extend g).comp (extend f) := by
    apply BasedMap.ext
    rintro (z|z) <;> rfl
  unfold send push
  rw [e,U.composition n (X := plus X) (Y := plus Y) (Z := plus Z)]
  rfl

def project (G : Geometry B) (dim : ∀ x, x ∈ skeletonLT B.X (s+1)) :
    U.H n (plus B.X) →+ U.H n (G.L s).obj :=
  push U n (plus B.X) (G.L s).obj (quotient G dim)

/-- A lift and its integral coordinate for an arbitrary map, with no
cellularity requirement on the given map. -/
theorem support (P : Truncation X (s+1)) (hX : Gap X s) (hp : Gap P.space.X s)
    (dim : ∀ x, x ∈ skeletonLT B.X (s+1)) (f : C(B.X,X))
    (y : U.H n (plus B.X)) (a : HZ (TopCat.of B.X) s) (b : U.H t star)
    (e : comparison G U h n t hn (project U n G dim y) = a ⊗ₜ[ℤ] b) :
    ∃ z : U.H n (plus P.space.X), send U n P.inc.map z = send U n f y ∧
      target P U hX hp n t hn (project U n (geometry P.space) P.full z) =
        (homologyFunctor ℤ ℤ (s : ℤ)).map (TopCat.ofHom f) a ⊗ₜ[ℤ] b := by
  obtain ⟨g,m,H,eq⟩ := topMap G U h P hX hp dim f
  refine ⟨send U n g.map y,?_,?_⟩
  · rw [← send_comp]
    exact DFunLike.congr_fun (U.homotopy n (X := plus B.X) (Y := plus X) _ _
      (plus_homotopy H)).symm y
  · have w := eq n t hn _ a b e
    unfold project at *
    rw [quotient_natural G _ U n m dim P.full] at w
    exact w
def Truncation.between {a b : ℕ} (p : Truncation X a) (q : Truncation X b)
    (le : a ≤ b) : C(p.space.X,q.space.X) :=
  ⟨fun x => ⟨x.val,skeletonLT_mono le x.property⟩,continuous_subtype_val.subtype_mk _⟩

lemma Truncation.lower {m : ℕ} (p : Truncation X m) (z : p.space.X) :
    z ∈ sk p.space (s-1 : ℤ) ↔ z.val ∈ skeletonLT X s := by
  unfold sk
  rw [show ((s : ℤ)-1+1).toNat = s by omega,
    show skeletonLT p.space.X s = _ from p.compat s]
  rfl

def layerPiece (P : Truncation X (s+1)) (G : Geometry P.space) {m : ℕ}
    (eq : skeletonLT X s = skeletonLT X m) :
    Piece (skeletonLT X (s+1)) (skeletonLT X m) where
  obj := (G.L s).obj
  q := quotient G P.full
  quot := by
    let e : ↥(skeletonLT X (s+1)) ≃ₜ ↥(sk P.space s) :=
      { toFun := fun z => ⟨z,(IncidenceIntegral.skUpper P.space s).ge (P.full z)⟩
        invFun := Subtype.val
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        continuous_toFun := continuous_id.subtype_mk _
        continuous_invFun := continuous_subtype_val }
    let a := e.sumCongr (Homeomorph.refl (PUnit : Type))
    have he : (quotient G P.full).hom.toFun = ⇑(G.L s).q.hom ∘ a := by
      funext x
      cases x <;> rfl
    have h := (G.L s).quot.comp a.isQuotientMap
    rw [← he] at h
    exact h
  base z := ((G.L s).base ⟨z,(IncidenceIntegral.skUpper P.space s).ge (P.full z)⟩).trans
    ((P.lower z).trans (by rw [eq]))
  sep x y h := by
    rcases (G.L s).sep ⟨x,(IncidenceIntegral.skUpper P.space s).ge (P.full x)⟩
      ⟨y,(IncidenceIntegral.skUpper P.space s).ge (P.full y)⟩ h with e|e
    · exact Or.inl (congrArg Subtype.val e)
    · exact Or.inr (eq ▸ (P.lower x).mp e)

theorem layerExact (P : Truncation X (s+1)) (G : Geometry P.space)
    {m : ℕ} (Q : Truncation X m) (le : m ≤ s+1) (eq : skeletonLT X s = skeletonLT X m) :
    ∃ δ : U.H (n+1) (G.L s).obj →+ U.H n (plus Q.space.X),
      ExactAt (send U n (Q.between P le)) (project U n G P.full) ∧
      ExactAt (project U (n+1) G P.full) δ ∧ ExactAt δ (send U n (Q.between P le)) := by
  let A := rawPiece (skeletonLT X m) (plusObj Q.space.X)
  let V := rawPiece (skeletonLT X (s+1)) (plusObj P.space.X)
  obtain ⟨l,hl,hg⟩ := pieceTriangle A V (layerPiece P G eq)
    (skeletonLT_mono le) (Set.empty_subset _) (extendsSkeleton _ _ _) (suspObj A.obj)
  have ef : l.f = extend (Q.between P le) := by
    apply BasedMap.ext
    rintro (x|⟨⟩)
    · exact hl x
    · exact l.f.point_eq
  have eg : l.g = quotient G P.full := by
    apply BasedMap.ext
    rintro (x|⟨⟩)
    · exact hg x
    · exact l.g.point_eq.trans (quotient G P.full).point_eq.symm
  have ex := U.cofiber n (A := A.obj) (X := V.obj) (C := (G.L s).obj) l.f l.cone l.sus
  refine ⟨Homology.boundary U.toGradedFunctor n l.cone l.sus,?_⟩
  unfold send project push
  rw [← ef,← eg]
  exact ex


end
open ThomLevels ThomLevels.CellAssembly JointTopology.Bundles.Grass JointTopology.Bundles
open P202.Topology P202.Homology.CellLocalization Cohomology
open KTheoryFoundations.RelativeObstructionStages
def cutoff (r : ℕ) : ℕ → ℕ
  | 0 => 2*r
  | k+1 => deg r k + 1

lemma cutoff_mono (r : ℕ) : Monotone (cutoff r) := by
  apply monotone_nat_of_le_succ
  intro k
  cases k <;> simp only [cutoff,deg] <;> omega

lemma cutoff_eq (ev : ∀ j, IsEmpty (Cell X (2*j+1))) (r k : ℕ) :
    skeletonLT X (deg r k) = skeletonLT X (cutoff r k) := by
  cases k with
  | zero => rfl
  | succ k =>
    apply Set.Subset.antisymm _ (skeletonLT_mono (by simp only [cutoff,deg]; omega))
    intro x hx
    simp only [skeletonLT,Set.mem_iUnion] at *
    obtain ⟨j,hj,c,hc⟩ := hx
    refine ⟨j,?_,c,hc⟩
    simp only [deg,cutoff] at *
    by_contra h
    have e : j = 2*(r+k)+1 := by omega
    subst j
    exact (ev _).false c

structure Filtration (X : Type) [TopologicalSpace X] [CWStructure X] (r : ℕ) where
  pos : 0 < r
  initial : Subsingleton ↥(skeletonLT X (cutoff r 0))
  ev : ∀ j, IsEmpty (Cell X (2*j+1))
  P : ∀ k, Truncation X (cutoff r k)

lemma thomFiltration (A : Utower) (r : ℕ) (hr : 0 < r) :
    ∃ w : CWStructure (A.level r), letI := w
      Nonempty (Filtration (A.level r) r) := by
  obtain ⟨w,unique,fin,dim⟩ := finiteThom A r
  let := w
  have atZero (x : ↥(skeletonLT (A.level r) (cutoff r 0))) :
      ∃ c, x.val ∈ openCell (A.level r) 0 c := by
    have h := x.property
    simp only [skeletonLT,Set.mem_iUnion,cutoff] at h
    obtain ⟨j,hj,c,hc⟩ := h
    rcases dim j c with rfl|⟨k,e⟩
    · exact ⟨c,hc⟩
    · unfold deg at e
      omega
  refine ⟨w,⟨hr,?_,?_,fun k => (truncate fin _).some⟩⟩
  · constructor
    intro x y
    obtain ⟨c,u,hu⟩ := atZero x
    obtain ⟨d,v,hv⟩ := atZero y
    cases (unique hr).elim c d
    exact Subtype.ext (hu.symm.trans ((congrArg _ (Subsingleton.elim u v)).trans hv))
  intro j
  constructor
  intro c
  rcases dim _ c with e | ⟨k,e⟩ <;> unfold deg at * <;> omega

section
namespace Filtration
variable (U : Homology.Theory.{0}) (n : ℤ)
variable {r : ℕ} (D : Filtration X r)

abbrev stage (k : ℕ) := plus (D.P k).space.X
abbrev step (k : ℕ) :=
  (D.P k).between (D.P (k+1)) (cutoff_mono r (Nat.le_succ k))

def top (k : ℕ) : Truncation X (deg r k + 1) := D.P (k+1)

abbrev layer (k : ℕ) := ((geometry (D.top k).space).L (deg r k)).obj

def identify (k : ℕ) : U.H n (D.layer k) ≃+
    HZ (TopCat.of X) (deg r k) ⊗[ℤ] U.H (n - deg r k) star :=
  target (D.top k) U (Gap.ofEven D.ev (r+k) (by have := D.pos; omega))
    (Gap.ofEven ((D.top k).even D.ev) (r+k) (by have := D.pos; omega)) n (n - deg r k) (by omega)

def proj (k : ℕ) : U.H n (D.stage (k+1)) →+
    HZ (TopCat.of X) (deg r k) ⊗[ℤ] U.H (n - deg r k) star :=
  (D.identify U n k).toAddMonoidHom.comp
    (project U n (geometry (D.top k).space) (D.top k).full)

theorem exact (k : ℕ) :
    ∃ δ : HZ (TopCat.of X) (deg r k) ⊗[ℤ] U.H (n+1 - deg r k) star →+ U.H n (D.stage k),
      ExactAt (send U n (D.step k)) (D.proj U n k) ∧
      ExactAt (D.proj U (n+1) k) δ ∧ ExactAt δ (send U n (D.step k)) := by
  obtain ⟨b,a,c,d⟩ := layerExact U n (D.top k) (geometry _) (D.P k)
    (cutoff_mono r (Nat.le_succ k)) (cutoff_eq D.ev r k)
  let e := D.identify U (n+1) k
  refine ⟨b.comp e.symm.toAddMonoidHom,?_,?_,?_⟩
  · intro x
    rw [proj,AddMonoidHom.comp_apply,AddEquiv.coe_toAddMonoidHom,AddEquiv.map_eq_zero_iff]
    exact a x
  · intro y
    obtain ⟨z,rfl⟩ := e.surjective y
    rw [AddMonoidHom.comp_apply,AddEquiv.coe_toAddMonoidHom,AddEquiv.symm_apply_apply,c]
    apply exists_congr
    intro x
    exact e.injective.eq_iff.symm
  · intro x
    refine (d x).trans ?_
    constructor
    · rintro ⟨y,rfl⟩
      exact ⟨e y,congrArg b (e.symm_apply_apply y)⟩
    · rintro ⟨y,rfl⟩
      exact ⟨e.symm y,rfl⟩

end Filtration
end
open P202.Topology.CellularApproximation

lemma descend {M N L : Type} [AddCommGroup M] [AddCommGroup N] [AddCommGroup L]
    (f : M →+ N) (g : M →+ L) (h : ∀ x, f x = 0 → g x = 0) :
    ∃ p : f.range →+ L, ∀ x, p ⟨f x,x,rfl⟩ = g x := by
  choose r hr using fun x : f.range => (show ∃ y, f y = x.val from x.property)
  have eq (a b) (e : f a = f b) : g a = g b := by
    apply sub_eq_zero.mp
    rw [← map_sub]
    exact h _ (by rw [map_sub,e,sub_self])
  refine ⟨⟨⟨fun x => g (r x),?_⟩,?_⟩,fun x => eq _ _ (hr _)⟩
  · exact (eq (r 0) 0 ((hr 0).trans (map_zero f).symm)).trans (map_zero g)
  · intro x y
    exact (eq (r (x+y)) (r x+r y) (by rw [hr,map_add,hr,hr]; rfl)).trans (map_add g _ _)

lemma tensorOnto {M N L ι : Type} [AddCommGroup M] [Module ℤ M]
    [AddCommGroup N] [AddCommGroup L] (b : Module.Basis ι ℤ M)
    (g : L →+ M ⊗[ℤ] N) (h : ∀ i x, ∃ y, g y = b i ⊗ₜ[ℤ] x) :
    Function.Surjective g := by
  intro z
  obtain ⟨v,rfl⟩ := (TensorProduct.equivFinsuppOfBasisLeft (N := N) b).symm.surjective z
  rw [TensorProduct.equivFinsuppOfBasisLeft_symm_apply]
  change _ ∈ g.range
  exact AddSubgroup.sum_mem _ fun i _ => h i (v i)

namespace Filtration
variable (U : Homology.Theory.{0}) (n : ℤ) {r : ℕ} (D : Filtration X r)

abbrev inc {i j : ℕ} (h : i ≤ j) :=
  (D.P i).between (D.P j) (cutoff_mono r h)
abbrev leg (k : ℕ) := send U n (D.P k).inc.map

lemma compat {i j : ℕ} (h : i ≤ j) (x : U.H n (D.stage i)) :
    D.leg U n j (send U n (D.inc h) x) = D.leg U n i x :=
  (send_comp U n (D.inc h) (D.P j).inc.map x).symm

lemma cont (hc : OrientedThomContinuitySpec.ContinuousPlus U) :
    (∀ x : U.H n (plus X), ∃ k y, D.leg U n k y = x) ∧
    ∀ k x, D.leg U n k x = 0 → ∃ j, ∃ (h : k ≤ j), send U n (D.inc h) x = 0 := by
  apply hc (TopCat.of X) (fun k => TopCat.of (D.P k).space.X) (plusObj X)
    (fun k => plusObj (D.P k).space.X) (fun k => (D.P k).inc.map)
    (fun _ _ h => D.inc h) _ (fun _ _ _ => rfl) _ _ n
  · intro i
    have cl := subcomplexClosed (skeletalSubcomplex X (cutoff r i))
    rw [skeletalSubcomplex_carrier] at cl
    exact cl.isClosedEmbedding_subtypeVal
  · intro x
    have hx : x ∈ ⋃ j, ⋃ c, openCell X j c := by rw [CWStructure.cover]; trivial
    obtain ⟨j,c,h⟩ := Set.mem_iUnion₂.mp hx
    exact ⟨j+1,⟨x,Set.mem_iUnion₂.mpr ⟨j,by simp only [cutoff,deg]; omega,
      Set.mem_iUnion.mpr ⟨c,h⟩⟩⟩,rfl⟩
  · intro S h
    apply (CWStructure.weak_topology _).mpr
    intro j c
    exact (h (j+1)).preimage ((characteristic X j c).continuous.subtype_mk
      (fun z => skeletonLT_mono (show j+1 ≤ cutoff r (j+1) by simp only [cutoff,deg]; omega)
        (closedCell_subset_skeletonLT j c (Set.mem_range_self z))))

lemma vertex (z : X) : Nonempty (D.P 0).space.X := by
  let := pointCells.{0}.choose
  obtain ⟨c,hc⟩ := pointCells.{0}.choose_spec.2
  obtain ⟨g,hg,_⟩ := P202.Topology.cellularApproximation
    (skeletalSubcomplex (PUnit : Type) 0) (ContinuousMap.const _ z) (by
      intro n x h
      have e := h.1
      rw [skeletalSubcomplex_carrier] at e
      simp [skeletonLT] at e)
  have h : Set.MapsTo g (skeletonLT (PUnit : Type) 1) (skeletonLT X 1) := by
    simpa only [skeleton,skeletonLT,Int.ofNat_le,Nat.lt_succ_iff] using hg 0
  exact ⟨⟨_,skeletonLT_mono (show 1 ≤ cutoff r 0 by have := D.pos; rw [cutoff]; omega)
    (h (Set.mem_iUnion₂.mpr ⟨0,by decide,Set.mem_iUnion.mpr ⟨c,hc⟩⟩))⟩⟩

lemma embedding (hc : OrientedThomContinuitySpec.ContinuousPlus U)
    (onto : ∀ k, Function.Surjective (D.proj U (n+1) k)) (i : ℕ) :
    Function.Injective (D.leg U n i) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  obtain ⟨j,h,hj⟩ := (D.cont U n hc).2 i x hx
  induction h with
  | refl =>
    have e : extend (D.inc (le_refl i)) = BasedMap.id (D.stage i).val := by
      apply BasedMap.ext
      rintro (x|x) <;> rfl
    unfold send push at hj
    rw [e,U.identity] at hj
    exact hj
  | @step j h ih =>
    apply ih
    obtain ⟨δ,_,a,b⟩ := D.exact U n j
    have h0 : send U n (D.step j) (send U n (D.inc h) x) = 0 :=
      (send_comp U n (D.inc h) (D.step j) x).symm.trans hj
    obtain ⟨y,hy⟩ := (b _).mp h0
    exact hy.symm.trans ((a y).mpr (onto j y))

end Filtration

def unitTensor {M N : Type} [AddCommGroup M] [Module ℤ M] [AddCommGroup N]
    (e : ℤ ≃+ M) : N ≃+ M ⊗[ℤ] N :=
  (TensorProduct.lid ℤ N).symm.toAddEquiv.trans (tensorRight e.toIntLinearEquiv N)

lemma unitTensor_apply {M N : Type} [AddCommGroup M] [Module ℤ M] [AddCommGroup N]
    (e : ℤ ≃+ M) (x : N) : unitTensor e x = e 1 ⊗ₜ[ℤ] x := by
  change e.toIntLinearEquiv.rTensor N (1 ⊗ₜ[ℤ] x) = _
  rw [LinearEquiv.rTensor_tmul]
  rfl

open OrientedThomContinuitySpec (ContinuousPlus GeometricColumn ReducedComparison shift obj Plus)
section
variable (A : Utower) (i : ℕ) [CWStructure (A.level i)] (D : Filtration (A.level i) i)
  (U : Homology.Theory.{0}) (V : ℤ → Type) [∀ n, AddCommGroup (V n)]
  {a : OrientedThomContinuitySpec.Plus (T A i)} (l : ∀ n, U.H (shift i n) (obj a) →+ V n)

abbrev imageMap (n : ℤ) (k : ℕ) :=
  (l n).comp (D.leg U (shift i n) k)

lemma column (n : ℤ) (k : ℕ) {C : Type} [AddCommGroup C]
    (u : C →+ V n) (v : ThomHomologySpec.B A i k)
    (h : GeometricColumn A i k U V l n C u v) :
    ∃ e : C ≃+ U.H (shift i n - deg i k) star, ∀ x,
      ∃ y, imageMap A i D U V l n (k+1) y = u x ∧
        D.proj U (shift i n) k y = v ⊗ₜ[ℤ] e x := by
  obtain ⟨J,G,d,lo,up,e,f,hf,y,w,hy,hw⟩ := h
  have dim : ∀ x, x ∈ skeletonLT J.X (deg i k+1) :=
    fun x => (IncidenceIntegral.skUpper J _).le (d x)
  have gap : Gap J.X (deg i k) := by
    refine ⟨?_,ThomHomology.includeIso J.X _ up⟩
    have eq : deg i k = deg i k - 1 + 1 := by have := D.pos; unfold deg; omega
    exact eq.symm ▸ ThomHomology.projectIso J.X (deg i k - 1) lo
  let m := shift i n
  let t := m - deg i k
  have hn : m = (deg i k : ℤ) + t := by unfold t; omega
  let b : U.H t star ≃+ HZ (TopCat.of J.X) (deg i k) ⊗[ℤ] U.H t star := unitTensor e
  let c := comparison G U gap m t hn
  let E := (w.trans c).trans b.symm
  refine ⟨E,fun x => ?_⟩
  have eq : c (project U m G dim (y x)) = e 1 ⊗ₜ[ℤ] E x := by
    have he : project U m G dim (y x) = w x := hw x
    rw [he,← unitTensor_apply]
    exact (b.apply_symm_apply (c (w x))).symm
  obtain ⟨z,hz,hp⟩ := support G U gap m t hn (D.top k)
    (Gap.ofEven D.ev (i+k) (by have := D.pos; omega))
    (Gap.ofEven ((D.top k).even D.ev) (i+k) (by have := D.pos; omega))
    dim f (y x) (e 1) (E x) eq
  rw [hf] at hp
  exact ⟨z,(congrArg (l n) hz).trans (hy x),hp⟩

lemma initialImage (hr : ReducedComparison A i U V l) (n : ℤ) :
    (imageMap A i D U V l n 0).range = ⊥ := by
  let := pointCells.{0}.choose
  let z := (D.vertex (A.level i).point).some
  let f : C((D.P 0).space.X, (PUnit : Type)) := ContinuousMap.const _ PUnit.unit
  let g : C((PUnit : Type), A.level i) := ContinuousMap.const _ z.val
  have eq : (D.P 0).inc.map = g.comp f := by
    ext x
    exact congrArg Subtype.val (D.initial.elim x z)
  apply le_bot_iff.mp
  rintro _ ⟨x,rfl⟩
  change D.leg U (shift i n) 0 x ∈ (l n).ker
  rw [(hr.2 n).2 pointObj z.val]
  refine ⟨send U (shift i n) f x,?_⟩
  unfold Filtration.leg
  rw [eq]
  exact (send_comp U _ f g x).symm

lemma kernel (hr : ReducedComparison A i U V l) (n : ℤ)
    (inj : ∀ j, Function.Injective (D.leg U (shift i n) j)) (k : ℕ)
    (x) (hx : imageMap A i D U V l n (k+1) x = 0) :
    D.proj U (shift i n) k x = 0 := by
  let := pointCells.{0}.choose
  let z := (D.vertex (A.level i).point).some
  let y : (D.P k).space.X := D.inc (Nat.zero_le k) z
  let f : C((PUnit : Type),(D.P k).space.X) := ContinuousMap.const _ y
  change D.leg U (shift i n) (k+1) x ∈ (l n).ker at hx
  rw [(hr.2 n).2 pointObj z.val] at hx
  obtain ⟨v,hv⟩ := hx
  obtain ⟨δ,h,_⟩ := D.exact U (shift i n) k
  apply (h x).mpr
  refine ⟨send U (shift i n) f v,inj _ ?_⟩
  exact (D.compat U _ (Nat.le_succ k) _).trans
    ((send_comp U _ f (D.P k).inc.map v).symm.trans hv)
end

def changeCoeff (P : Type) [AddCommGroup P] [Module ℤ P] {M N : Type}
    [AddCommGroup M] [AddCommGroup N] (e : M ≃+ N) : P ⊗[ℤ] M ≃+ P ⊗[ℤ] N :=
  ⟨(e.toIntLinearEquiv.lTensor P).toEquiv,fun x y => map_add (e.toIntLinearEquiv.lTensor P) x y⟩

theorem calculation : OrientedThomFiltrationSpec.calculation := by
  intro A t i hi U hc V instV a l hr C instC p coeff u hu n
  obtain ⟨w,⟨D⟩⟩ := thomFiltration A i hi
  let := w
  have onto (m : ℤ) (k : ℕ) : Function.Surjective (D.proj U (shift i m) k) := by
    apply tensorOnto (t i k hi)
    intro j x
    obtain ⟨e,h⟩ := column A i D U V l m k _ _ (hu m k j)
    obtain ⟨b,rfl⟩ := e.surjective x
    obtain ⟨y,_,hy⟩ := h b
    exact ⟨y,hy⟩
  have inj : ∀ j, Function.Injective (D.leg U (shift i n) j) := by
    apply D.embedding U _ hc
    rw [show OrientedThomContinuitySpec.shift i n + 1 = OrientedThomContinuitySpec.shift i (n+1) by unfold OrientedThomContinuitySpec.shift; omega]
    exact onto _
  let f := imageMap A i D U V l n
  let F := fun k => (f k).range
  choose q hq using fun k => descend (f (k+1)) (D.proj U (shift i n) k)
    (kernel A i D U V l hr n inj k)
  let e (k) : U.H (shift i n - deg i k) star ≃+ C n k := (coeff n k).some.symm
  let b (k) := changeCoeff (ThomHomologySpec.B A i k) (e k)
  let proj (k) := (b k).toAddMonoidHom.comp (q k)
  have compat (k) (x) : f (k+1) (send U (shift i n) (D.step k) x) = f k x :=
    congrArg (l n) (D.compat U _ (Nat.le_succ k) x)
  refine ⟨F,monotone_nat_of_le_succ ?_,initialImage A i D U V l hr n,?_,proj,?_,?_⟩
  · rintro k _ ⟨x,rfl⟩
    exact ⟨_,compat k x⟩
  · intro y
    obtain ⟨x,rfl⟩ := (hr.2 n).1 y
    obtain ⟨k,z,hz⟩ := (D.cont U (shift i n) hc).1 x
    exact ⟨k,z,congrArg (l n) hz⟩
  · rintro k ⟨_,x,rfl⟩
    change b k (q k ⟨f (k+1) x,_⟩) = 0 ↔ f (k+1) x ∈ (f k).range
    rw [AddEquiv.map_eq_zero_iff,hq]
    obtain ⟨δ,h,_⟩ := D.exact U (shift i n) k
    constructor
    · intro hx
      obtain ⟨y,rfl⟩ := (h x).mp hx
      exact ⟨y,(compat k y).symm⟩
    · rintro ⟨y,hy⟩
      have eq := congrArg (q k) (show (⟨f (k+1) x,x,rfl⟩ : F (k+1)) =
          ⟨_,send U (shift i n) (D.step k) y,rfl⟩ from
        Subtype.ext (hy.symm.trans (compat k y).symm))
      rw [hq,hq] at eq
      exact eq.trans ((h _).mpr ⟨y,rfl⟩)
  · intro k j
    obtain ⟨g,h⟩ := column A i D U V l n k _ _ (hu n k j)
    choose z hz eq using h
    refine ⟨fun x => ⟨z x,hz x⟩,g.trans (e k),fun x => ?_⟩
    have he : (⟨u n k j x,z x,hz x⟩ : F (k+1)) = ⟨_,z x,rfl⟩ := Subtype.ext (hz x).symm
    rw [he]
    exact congrArg (b k) ((hq k (z x)).trans (eq x))

end IndexGeometry.TOP05.OrientedThomFiltration
