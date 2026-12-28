import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Common.LocalSystems
import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Spin.TotalComparison

noncomputable section
open CategoryTheory
open scoped Simplicial
open P202Specs.SingularChains (Simplex face)
open P202Specs.RelativeSingularChains (Pair)
open P202Specs.SmallChainHomology (OpenCover)
open Geo0702.CoverComplex.Spec (Tuple intersection delete supported face_supported)
open JointTopology.LocalSystems (System Fiber inside inside_face faceTransport)
open Top03Specs.LocalSingular (simplexArrow precompose)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 200000

namespace JointTopology.BCoverGrid
universe u v w z
variable {R : Type u} [CommRing R] {P : Pair.{w}} {ι : Type z} [LinearOrder ι]

/-- A family of singular simplices closed under taking faces. -/
structure Family (P : Pair.{w}) where
  mem : ∀ {n}, Simplex P.space n → Prop
  closed : ∀ {n} {s : Simplex P.space (n+1)}, mem s → ∀ i, mem (face i s)

variable (L : System.{u,v} R P.space) (U : OpenCover P.space ι)

def patch (P : Pair.{w}) (S : Set P.space) : Family P where
  mem := supported S
  closed h i := face_supported h i

def smallFamily : Family P where
  mem s := ∃ i, supported (U.sets i) s
  closed h i := by obtain ⟨k,hk⟩ := h; exact ⟨k, face_supported hk i⟩

abbrev Coord (D : Family P) (n : ℕ) := {s : Simplex P.space n // D.mem s}

def relative (D : Family P) (n : ℕ) :
    Submodule R ((s : Coord D n) → Fiber L s.val) where
  carrier := {a | ∀ s, inside P s.val → a s = 0}
  zero_mem' := fun _ _ => rfl
  add_mem' := fun ha hb s h => by rw [Pi.add_apply, ha s h, hb s h, add_zero]
  smul_mem' := fun r _ ha s h => by rw [Pi.smul_apply, ha s h, smul_zero]

def restriction {D E : Family P} (h : ∀ {n} (s : Simplex P.space n), D.mem s → E.mem s)
    (q : ℕ) : relative L E q →ₗ[R] relative L D q where
  toFun a := ⟨fun s => a.val ⟨s.val,h _ s.property⟩, fun _ hs => a.property _ hs⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def coface (D : Family P) {q : ℕ} (i : Fin (q+2)) :
    relative L D q →ₗ[R] relative L D (q+1) :=
  (LinearMap.pi (φ := fun s : Coord D (q+1) => Fiber L s.val) fun s =>
    (faceTransport L i s.val).symm.toLinearMap.comp
      (LinearMap.proj (φ := fun t : Coord D q => Fiber L t.val)
        ⟨face i s.val, D.closed s.property i⟩)).restrict (by
    intro a ha
    change ∀ t : Coord D q, inside P t.val → a t = 0 at ha
    intro s hs
    rw [LinearMap.pi_apply, LinearMap.comp_apply, LinearMap.proj_apply,
      ha ⟨face i s.val, D.closed s.property i⟩ (inside_face P hs i), map_zero])

abbrev C (p q : ℕ) := (t : Tuple ι p) → relative L (patch P (intersection U t)) q

def omitIndex {p : ℕ} (q : ℕ) (i : Fin (p+2)) : C L U p q →ₗ[R] C L U (p+1) q :=
  LinearMap.pi fun t => (restriction L (E := patch P (intersection U (delete t i)))
    (D := patch P (intersection U t)) (fun _ hs _ hx =>
      Set.mem_iInter.mpr fun j => Set.mem_iInter.mp (hs hx) (i.succAbove j)) q).comp
        (LinearMap.proj (delete t i))

def horizontal (p q : ℕ) : C L U p q →ₗ[R] C L U (p+1) q :=
  ∑ i : Fin (p+2), (-1 : ℤ)^i.val • omitIndex L U q i

def differential (D : Family P) (q : ℕ) : relative L D q →ₗ[R] relative L D (q+1) :=
  ∑ i : Fin (q+2), (-1 : ℤ)^i.val • coface L D i

def vertical (p q : ℕ) : C L U p q →ₗ[R] C L U p (q+1) :=
  LinearMap.pi fun t => (differential L (patch P (intersection U t)) q).comp
    (LinearMap.proj t)

def augmentation (q : ℕ) : relative L (smallFamily U) q →ₗ[R] C L U 0 q :=
  LinearMap.pi fun t => restriction L (E := smallFamily U) (D := patch P (intersection U t))
    (fun _ hs => ⟨t 0, fun _ hx => Set.mem_iInter.mp (hs hx) 0⟩) q

private lemma alternatingSquare {A B D : Type*} [AddCommGroup A] [AddCommGroup B]
    [AddCommGroup D] [Module R A] [Module R B] [Module R D] {n : ℕ}
    (f : Fin (n+2) → A →ₗ[R] B) (g : Fin (n+3) → B →ₗ[R] D)
    (h : ∀ i j, (g i).comp (f j) = (g (i.succAbove j)).comp (f (j.predAbove i))) :
    (∑ i, (-1 : ℤ)^i.val • g i).comp (∑ j, (-1 : ℤ)^j.val • f j) = 0 := by
  ext x : 1
  simp only [LinearMap.comp_apply, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.zero_apply]
  simp only [map_sum, map_zsmul, Finset.smul_sum, smul_smul, ← pow_add, ← Finset.sum_product']
  apply Finset.sum_ninvolution (fun ij => (ij.1.succAbove ij.2, ij.2.predAbove ij.1))
  · intro ⟨i,j⟩
    dsimp
    rw [Fin.neg_one_pow_succAbove_add_predAbove, show g (i.succAbove j) (f (j.predAbove i) x) = g i (f j x) from DFunLike.congr_fun (h i j).symm x, neg_smul, add_neg_cancel]
  · rintro ⟨i,j⟩ _ e
    exact Fin.succAbove_ne i j (congrArg Prod.fst e)
  · simp
  · intro ⟨i,j⟩
    exact Prod.ext (Fin.succAbove_succAbove_predAbove i j)
      (Fin.predAbove_predAbove_succAbove i j)

lemma horizontalSquare (p q : ℕ) :
    (horizontal L U (p+1) q).comp (horizontal L U p q) = 0 := by
  apply alternatingSquare
  intro i j
  ext a t : 2
  apply Subtype.ext
  funext s
  have e : delete (delete t i) j = delete (delete t (i.succAbove j)) (j.predAbove i) := by
    ext k
    exact congrArg t (Fin.succAbove_succAbove_succAbove_predAbove i j k).symm
  have aux (x y : Tuple ι p) (hx : supported (intersection U x) s.val)
      (hy : supported (intersection U y) s.val) (he : x = y) :
      (a x).val ⟨s.val,hx⟩ = (a y).val ⟨s.val,hy⟩ := by subst y; rfl
  exact aux _ _ _ _ e

open Top03Specs.LocalSingular (vertex simplexArrow_comp)

private lemma congrTransport {q : ℕ} {D : Family P} (a : relative L D q)
    (s : Simplex P.space (q+2)) (x y : Coord D q)
    (f : FundamentalGroupoid.mk (vertex s 0) ⟶ FundamentalGroupoid.mk (vertex x.val 0))
    (g : FundamentalGroupoid.mk (vertex s 0) ⟶ FundamentalGroupoid.mk (vertex y.val 0))
    (e : x.val = y.val) (h : HEq f g) :
    L.map (inv f) (a.val x) = L.map (inv g) (a.val y) := by
  have := Subtype.ext e
  subst y
  rw [eq_of_heq h]

lemma differentialSquare (D : Family P) (q : ℕ) :
    (differential L D (q+1)).comp (differential L D q) = 0 := by
  apply alternatingSquare
  intro i j
  ext a : 1
  apply Subtype.ext
  funext s
  have e : SimplexCategory.δ j ≫ SimplexCategory.δ i =
      SimplexCategory.δ (j.predAbove i) ≫ SimplexCategory.δ (i.succAbove j) := by
    ext k
    exact congrArg Fin.val (Fin.succAbove_succAbove_succAbove_predAbove i j k).symm
  let x (b : Fin (q+3)) (c : Fin (q+2)) : Coord D q :=
    ⟨face c (face b s.val), D.closed (D.closed s.property b) c⟩
  let F (b : Fin (q+3)) := (SimplexCategory.δ b).op
  let G (c : Fin (q+2)) := (SimplexCategory.δ c).op
  have eq : F i ≫ G j = F (i.succAbove j) ≫ G (j.predAbove i) :=
    congrArg Quiver.Hom.op e
  have val (b : Fin (q+3)) (c : Fin (q+2)) :
      ((coface L D b) ((coface L D c) a)).val s =
      L.map (inv (simplexArrow (F b) s.val ≫ simplexArrow (G c) (face b s.val)))
        (a.val (x b c)) := by
    rw [IsIso.inv_comp, Functor.map_comp, ← Groupoid.inv_eq_inv, ← Groupoid.inv_eq_inv]
    rfl
  rw [LinearMap.comp_apply, LinearMap.comp_apply, val, val]
  refine congrTransport L a s.val (x i j) (x _ _) _ _ ?_ ?_
  · have hm := congrArg (fun f => (TopCat.toSSet.obj P.space).map f) eq
    rw [Functor.map_comp, Functor.map_comp] at hm
    exact congrArg (fun f : Simplex P.space (q+2) ⟶ Simplex P.space q => f s.val) hm
  · exact (simplexArrow_comp (F i) (G j) s.val).symm.trans
      ((by rw [eq] : HEq (simplexArrow (F i ≫ G j) s.val)
        (simplexArrow (F (i.succAbove j) ≫ G (j.predAbove i)) s.val)).trans
        (simplexArrow_comp _ _ s.val))

lemma restriction_d {D E : Family P} (h : ∀ {n} (s : Simplex P.space n), D.mem s → E.mem s)
    (q : ℕ) (a : relative L E q) :
    differential L D q (restriction L h q a) =
      restriction L h (q+1) (differential L E q a) := by
  simp only [differential, LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_zsmul]
  apply Finset.sum_congr rfl
  intro i _
  rfl

lemma commute (p q : ℕ) :
    (vertical L U (p+1) q).comp (horizontal L U p q) =
      (horizontal L U p (q+1)).comp (vertical L U p q) := by
  ext a : 1
  simp only [LinearMap.comp_apply, horizontal, LinearMap.sum_apply, LinearMap.smul_apply,
    map_sum, map_zsmul]
  apply Finset.sum_congr rfl
  intro i _
  congr 1
  funext t
  simp only [vertical, omitIndex, LinearMap.pi_apply, LinearMap.comp_apply, LinearMap.proj_apply]
  apply restriction_d
  exact fun _ hs _ hx => Set.mem_iInter.mpr fun j => Set.mem_iInter.mp (hs hx) (i.succAbove j)

lemma verticalSquare (p q : ℕ) :
    (vertical L U p (q+1)).comp (vertical L U p q) = 0 := by
  ext a t : 2
  exact DFunLike.congr_fun (differentialSquare L (patch P (intersection U t)) q) (a t)

def column (p : ℕ) : CochainComplex (ModuleCat.{max v w z} R) ℕ :=
  CochainComplex.of (fun q => ModuleCat.of R (C L U p q))
    (fun q => ModuleCat.ofHom (vertical L U p q))
    (fun q => ModuleCat.hom_ext (verticalSquare L U p q))

def columnMap (p : ℕ) : column L U p ⟶ column L U (p+1) :=
  CochainComplex.ofHom (fun q => ModuleCat.ofHom (horizontal L U p q)) (by
    intro q
    simp only [column, CochainComplex.of_d]
    apply ModuleCat.hom_ext
    exact commute L U p q)

def grid : Geo0702.TotalComparison.Spec.Grid.{u,max v w z} R :=
  CochainComplex.of (column L U) (columnMap L U) (by
    intro p
    ext q : 1
    apply ModuleCat.hom_ext
    exact horizontalSquare L U p q)

abbrev total := Geo0702.TotalComparison.Spec.Total (grid L U)

abbrev degreeRaise := @Geo0702.TotalComparison.Spec.degreeRaise.{u,v}

/-- Raise the universe of small cochains to that of the tuple product. -/
def smallComplex : CochainComplex (ModuleCat.{max v w z} R) ℕ :=
  CochainComplex.of (fun q => ModuleCat.of R (ULift.{z} (relative L (smallFamily U) q)))
    (fun q => ModuleCat.ofHom (ULift.moduleEquiv.symm.toLinearMap.comp
      ((differential L (smallFamily U) q).comp ULift.moduleEquiv.toLinearMap))) (by
      intro q
      apply ModuleCat.hom_ext
      ext x : 1
      exact congrArg ULift.up (DFunLike.congr_fun (differentialSquare L (smallFamily U) q) x.down))

def augment (q : ℕ) : (smallComplex L U).X q ⟶ ((grid L U).X 0).X q :=
  ModuleCat.ofHom ((augmentation L U q).comp ULift.moduleEquiv.toLinearMap)

lemma augment_zero (q : ℕ) :
    augment L U q ≫ ((grid L U).d 0 1).f q = 0 := by
  change augment L U q ≫ (columnMap L U 0).f q = 0
  apply ModuleCat.hom_ext
  ext a : 1
  change horizontal L U 0 q (augmentation L U q a.down) = 0
  rw [horizontal, LinearMap.sum_apply, Fin.sum_univ_succ, Fin.sum_univ_one]
  simp only [Fin.val_zero, Fin.val_succ, Nat.zero_add, pow_zero, pow_one, one_smul, neg_smul]
  exact add_neg_cancel (omitIndex L U (p := 0) q 0 (augmentation L U q a.down))

lemma augment_comm (q : ℕ) :
    augment L U q ≫ ((grid L U).X 0).d q (q+1) =
      (smallComplex L U).d q (q+1) ≫ augment L U (q+1) := by
  dsimp only [grid, column, smallComplex]
  rw [CochainComplex.of_d, CochainComplex.of_d]
  apply ModuleCat.hom_ext
  ext a : 1
  change vertical L U 0 q (augmentation L U q a.down) =
    augmentation L U (q+1) (differential L (smallFamily U) q a.down)
  funext t
  simp only [vertical, augmentation, LinearMap.pi_apply, LinearMap.comp_apply, LinearMap.proj_apply]
  apply restriction_d
  exact fun _ hs => ⟨t 0, fun _ hx => Set.mem_iInter.mp (hs hx) 0⟩

open ComplexShape

def smallToTotal : smallComplex L U ⟶ total L U := by
  let K := grid L U
  refine CochainComplex.ofHom (fun q => augment L U q ≫ K.ιTotal (up ℕ) 0 q q (Nat.zero_add _)) ?_
  intro q
  have h : K.ιTotal (up ℕ) 0 q q (Nat.zero_add _) ≫ (K.total (up ℕ)).d q (q+1) =
      (K.d 0 1).f q ≫ K.ιTotal (up ℕ) 1 q (q+1) (Nat.add_comm 1 q) +
      (K.X 0).d q (q+1) ≫ K.ιTotal (up ℕ) 0 (q+1) (q+1) (Nat.zero_add _) := by
    change _ ≫ (K.D₁ (up ℕ) q (q+1) + K.D₂ (up ℕ) q (q+1)) = _
    rw [Preadditive.comp_add, K.ι_D₁, K.ι_D₂,
      K.d₁_eq (up ℕ) (show (up ℕ).Rel 0 1 from rfl) _ _ (show 1+q=q+1 by omega),
      K.d₂_eq (up ℕ) _ (show (up ℕ).Rel q (q+1) from rfl) _ (Nat.zero_add (q+1))]
    change (1 : ℤˣ) • _ + ((-1 : ℤˣ)^0) • _ = _
    rw [pow_zero, one_smul, one_smul]
  change (augment L U q ≫ K.ιTotal (up ℕ) 0 q q (Nat.zero_add _)) ≫ (K.total (up ℕ)).d q (q+1) = _
  dsimp only [K] at h ⊢
  rw [Category.assoc, h, Preadditive.comp_add, ← Category.assoc (augment L U q),
    ← Category.assoc (augment L U q), augment_zero, Limits.zero_comp, zero_add,
    augment_comm, Category.assoc]
set_option linter.checkUnivs false
private abbrev typeOf {α : Sort _} (_ : α) := α

abbrev patch_value := @patch.{w}
abbrev patch_type := typeOf (@patch.{w})
abbrev smallFamily_value := @smallFamily.{w,z}
abbrev smallFamily_type := typeOf (@smallFamily.{w,z})
abbrev relative_value := @relative.{u,v,w}
abbrev relative_type := typeOf (@relative.{u,v,w})
abbrev restriction_value := @restriction.{u,v,w}
abbrev restriction_type := typeOf (@restriction.{u,v,w})
abbrev coface_value := @coface.{u,v,w}
abbrev coface_type := typeOf (@coface.{u,v,w})
abbrev C_value := @C.{u,v,w,z}
abbrev C_type := typeOf (@C.{u,v,w,z})
abbrev omitIndex_value := @omitIndex.{u,v,w,z}
abbrev omitIndex_type := typeOf (@omitIndex.{u,v,w,z})
abbrev horizontal_value := @horizontal.{u,v,w,z}
abbrev horizontal_type := typeOf (@horizontal.{u,v,w,z})
abbrev differential_value := @differential.{u,v,w}
abbrev differential_type := typeOf (@differential.{u,v,w})
abbrev vertical_value := @vertical.{u,v,w,z}
abbrev vertical_type := typeOf (@vertical.{u,v,w,z})
abbrev augmentation_value := @augmentation.{u,v,w,z}
abbrev augmentation_type := typeOf (@augmentation.{u,v,w,z})
abbrev column_value := @column.{u,v,w,z}
abbrev column_type := typeOf (@column.{u,v,w,z})
abbrev columnMap_value := @columnMap.{u,v,w,z}
abbrev columnMap_type := typeOf (@columnMap.{u,v,w,z})
abbrev grid_value := @grid.{u,v,w,z}
abbrev grid_type := typeOf (@grid.{u,v,w,z})
abbrev total_value := @total.{u,v,w,z}
abbrev total_type := typeOf (@total.{u,v,w,z})
abbrev degreeRaise_value := @degreeRaise.{u,v}
abbrev degreeRaise_type := typeOf (@degreeRaise.{u,v})
abbrev smallComplex_value := @smallComplex.{u,v,w,z}
abbrev smallComplex_type := typeOf (@smallComplex.{u,v,w,z})
abbrev augment_value := @augment.{u,v,w,z}
abbrev augment_type := typeOf (@augment.{u,v,w,z})
abbrev smallToTotal_value := @smallToTotal.{u,v,w,z}
abbrev smallToTotal_type := typeOf (@smallToTotal.{u,v,w,z})

end JointTopology.BCoverGrid
