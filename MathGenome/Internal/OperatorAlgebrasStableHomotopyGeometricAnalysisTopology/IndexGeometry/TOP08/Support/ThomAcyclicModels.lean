import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.ThomAcyclicModels
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Topology.SingularChains
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

noncomputable section
open CategoryTheory CategoryTheory.Limits HomologicalComplex Opposite
open scoped Simplicial
open IndexGeometry.TOP05.OrdinarySpec P202Specs.SingularChains P202.SingularChains
universe u
namespace IndexGeometry.TOP08.ThomAcyclicModels
open Spec
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 800000

abbrev up := Spec.up
abbrev upHomology := Spec.upHomology

theorem natural : Spec.natural.{u} := by
  intro k i C E f
  unfold Spec.upHomology Spec.up
  apply (cancel_epi ((C.restriction (translation k)).homologyπ i)).mp
  erw [homologyπ_naturality_assoc, homologyπ_restrictionHomologyIso_hom,
    homologyπ_restrictionHomologyIso_hom_assoc, homologyπ_naturality,
    ← Category.assoc]
  conv => rhs; rw [← Category.assoc]
  apply congrArg (· ≫ E.homologyπ (i+k))
  apply (cancel_mono (E.iCycles ((translation k).f i))).mp
  simp [restrictionXIso]

theorem baseChange : Spec.baseChange.{u} := by
  intro X Y b D h n σ
  exact h n (σ ≫ b)

variable {X : TopCat.{u}}
abbrev deg (D : Over X ⥤ Ch.{u}) (i : ℤ) := D ⋙ HomologicalComplex.eval _ _ i
abbrev Mod := ModuleCat.{u} ℤ

def gen {Y : TopCat.{u}} {n : ℕ} (s : Δ n ⟶ Y) : (sing.obj Y).X (n : ℤ) :=
  (ordinaryNonnegativeIso ℤ ℤ Y n).inv (Finsupp.single (ULift.up s : Simplex Y n) 1)

lemma gen_map {Y Z : TopCat.{u}} {n : ℕ} (s : Δ n ⟶ Y) (f : Y ⟶ Z) :
    (sing.map f).f n (gen s) = gen (s ≫ f) := by
  have e : (degreeEmbedding 0).f n = (n : ℤ) := by change (0 : ℤ) + n = n; omega
  change (extendMap (chainMap ℤ ℤ f) (degreeEmbedding 0)).f _ _ = _
  rw [extendMap_f _ _ e]
  unfold gen ordinaryNonnegativeIso
  simp only [ModuleCat.comp_apply]
  erw [Iso.inv_hom_id_apply]
  change (ordinaryNonnegativeIso ℤ ℤ Z n).inv (Finsupp.mapDomain ((TopCat.toSSet.map f).app (op ⦋n⦌))
    (Finsupp.single (ULift.up s : Simplex Y n) (1 : ℤ))) = _
  rw [Finsupp.mapDomain_single]
  rfl

lemma gen_ext {Y : TopCat.{u}} {n : ℕ} {A : Mod.{u}}
    {f g : (sing.obj Y).X n ⟶ A} (h : ∀ s : Δ n ⟶ Y, f (gen s) = g (gen s)) :
    f = g := by
  apply (cancel_epi (ordinaryNonnegativeIso ℤ ℤ Y n).inv).mp
  apply ModuleCat.hom_ext
  apply Finsupp.lhom_ext
  intro s m
  have e : Finsupp.single s m = m • Finsupp.single s (1 : ℤ) := by
    simp [Finsupp.smul_single]
  rw [e, map_zsmul, map_zsmul]
  exact congrArg (m • ·) (h s.down)

variable {E : Over X ⥤ Mod.{u}} {n : ℕ}

def simplexArrow {T : Over X} (s : Δ n ⟶ T.left) :
    Over.mk (s ≫ T.hom) ⟶ T := Over.homMk s rfl

def extendAt (y : ∀ σ : Δ n ⟶ X, E.obj (Over.mk σ)) (T : Over X) :
    (sing.obj T.left).X n ⟶ E.obj T :=
  (ordinaryNonnegativeIso ℤ ℤ T.left n).hom ≫
    ModuleCat.ofHom (Finsupp.linearCombination ℤ (fun s : Simplex T.left n =>
      E.map (simplexArrow (T := T) s.down) (y (s.down ≫ T.hom))))

lemma extendAt_gen (y : ∀ σ : Δ n ⟶ X, E.obj (Over.mk σ)) (T : Over X)
    (s : Δ n ⟶ T.left) :
    extendAt y T (gen s) = E.map (simplexArrow (T := T) s) (y (s ≫ T.hom)) := by
  unfold extendAt gen
  rw [ModuleCat.comp_apply]
  erw [Iso.inv_hom_id_apply]
  simp
  erw [Finsupp.linearCombination_single, one_smul]

lemma extendAt_arrow (y : ∀ σ : Δ n ⟶ X, E.obj (Over.mk σ)) {T : Over X}
    {σ : Δ n ⟶ X} (f : Over.mk σ ⟶ T) :
    extendAt y T (gen (Y := T.left) (n := n) f.left) = E.map f (y σ) := by
  have w : f.left ≫ T.hom = σ := Over.w f
  suffices ∀ (s : Δ n ⟶ T.left), f.left = s → s ≫ T.hom = σ →
      extendAt y T (gen s) = E.map f (y σ) from this f.left rfl w
  intro s hs hw
  clear w
  subst σ
  rw [extendAt_gen]
  have eq : simplexArrow (T := T) s = f := Over.OverMorphism.ext hs.symm
  rw [eq]

def free (y : ∀ σ : Δ n ⟶ X, E.obj (Over.mk σ)) : deg (S X) n ⟶ E where
  app := extendAt y
  naturality T U f := by
    apply gen_ext (Y := T.left) (n := n)
    intro s
    change extendAt y U ((sing.map f.left).f n (gen s)) = E.map f (extendAt y T (gen s))
    rw [gen_map, extendAt_gen y T, ← ModuleCat.comp_apply, ← E.map_comp]
    exact extendAt_arrow y (simplexArrow (T := T) s ≫ f)

lemma free_id (y : ∀ σ : Δ n ⟶ X, E.obj (Over.mk σ)) (σ : Δ n ⟶ X) :
    (free y).app (Over.mk σ) (gen (𝟙 (Δ n))) = y σ := by
  exact (extendAt_arrow y (𝟙 (Over.mk σ))).trans (by rw [E.map_id]; rfl)

lemma free_ext {a b : deg (S X) n ⟶ E}
    (h : ∀ σ : Δ n ⟶ X, a.app (Over.mk σ) (gen (𝟙 (Δ n))) =
      b.app (Over.mk σ) (gen (𝟙 (Δ n)))) : a = b := by
  ext T : 2
  apply gen_ext (Y := T.left) (n := n)
  intro s
  let f := simplexArrow (T := T) s
  have aux (c : deg (S X) n ⟶ E) :
      c.app T (gen s) = E.map f (c.app _ (gen (𝟙 (Δ n)))) := by
    rw [← ModuleCat.comp_apply, ← c.naturality]
    change _ = c.app T ((sing.map s).f n (gen (𝟙 (Δ n))))
    rw [gen_map, Category.id_comp]
  exact (aux a).trans ((congrArg (E.map f) (h _)).trans (aux b).symm)

variable {D : Over X ⥤ Ch.{u}}
def diff (D : Over X ⥤ Ch.{u}) (i j : ℤ) : deg D i ⟶ deg D j where
  app T := (D.obj T).d i j
  naturality _ _ f := (D.map f).comm i j

@[simp, reassoc] lemma dd (D : Over X ⥤ Ch.{u}) (i j k : ℤ) :
    diff D i j ≫ diff D j k = 0 := by
  ext T : 2
  exact (D.obj T).d_comp_d i j k

lemma fill {j : ℤ} (a : deg (S X) n ⟶ deg D j)
    (h : ∀ σ : Δ n ⟶ X, (a.app (Over.mk σ) ≫ (D.obj (Over.mk σ)).pOpcycles j) (gen (𝟙 (Δ n))) = 0) :
    ∃ b : deg (S X) n ⟶ deg D (j+1), b ≫ diff D (j+1) j = a := by
  have ex (σ : Δ n ⟶ X) : ∃ x : (D.obj (Over.mk σ)).X (j+1),
      (D.obj (Over.mk σ)).d (j+1) j x = a.app (Over.mk σ) (gen (𝟙 (Δ n))) := by
    let K := D.obj (Over.mk σ)
    let c := ShortComplex.mk _ _ (K.d_pOpcycles (j+1) j)
    have hc := c.exact_of_g_is_cokernel (K.opcyclesIsCokernel _ _ (ComplexShape.prev_eq' _ rfl))
    exact (c.moduleCat_exact_iff.mp hc) _ (h σ)
  choose y hy using ex
  refine ⟨free (E := deg D (j+1)) y, free_ext ?_⟩
  intro σ
  rw [NatTrans.comp_app, ModuleCat.comp_apply, free_id]
  exact hy σ

lemma fillPos (hD : Acyclic D) {j : ℤ} (hj : 0 < j)
    (a : deg (S X) n ⟶ deg D j) (ha : a ≫ diff D j (j-1) = 0) :
    ∃ b : deg (S X) n ⟶ deg D (j+1), b ≫ diff D (j+1) j = a := by
  apply fill
  intro σ
  let T := Over.mk σ
  let K := D.obj T
  have hz : a.app T ≫ K.d j (j-1) = 0 := NatTrans.congr_app ha T
  let l := K.liftCycles (a.app T) (j-1) (ComplexShape.next_eq' _ (sub_add_cancel _ 1)) hz
  have e : l ≫ K.homologyπ j = 0 := (hD n σ j hj).eq_of_tgt _ _
  have el : l ≫ K.iCycles j = a.app T := K.liftCycles_i _ _ _ _
  change (a.app T ≫ K.pOpcycles j) (gen (𝟙 (Δ n))) = 0
  rw [← el, Category.assoc, ← homology_π_ι, ← Category.assoc, e, zero_comp]
  rfl

def terminal : Δ.{u} 0 ⟶ pt.{u} := TopCat.ofHom (.const _ PUnit.unit)
def center : pt.{u} ⟶ Δ.{u} 0 := TopCat.ofHom (.const _ default)

lemma center_left : terminal.{u} ≫ center = 𝟙 _ := by
  ext z
  exact Subsingleton.elim _ _

def origin (σ : Δ 0 ⟶ X) : point (σ default) ⟶ Over.mk σ :=
  Over.homMk center rfl

def classMap (Y : TopCat.{u}) : (sing.obj Y).X 0 ⟶ (sing.obj Y).homology 0 :=
  ((sing.obj Y).iCyclesIso 0 (-1) (ComplexShape.next_eq' _ (by decide))
    (ordinary_boundary_zero ℤ ℤ Y _)).inv ≫ (sing.obj Y).homologyπ 0

lemma classMap_eq (Y : TopCat.{u}) :
    (sing.obj Y).iCycles 0 ≫ classMap Y = (sing.obj Y).homologyπ 0 := by
  unfold classMap
  rw [← Category.assoc, iCyclesIso_hom_inv_id, Category.id_comp]

lemma initial (a : Data D) :
    ∃ b : deg (S X) 0 ⟶ deg D 0, b ≫ diff D 0 (-1) = 0 ∧
      ∀ x : X, b.app (point x) ≫ (D.obj (point x)).pOpcycles 0 =
        classMap pt ≫ a x ≫ (D.obj (point x)).homologyι 0 := by
  have ex (x : X) := (ModuleCat.epi_iff_surjective
    ((D.obj (point x)).homologyπ 0)).mp inferInstance (a x (classMap pt (gen terminal)))
  choose z hz using ex
  let y (σ : Δ 0 ⟶ X) := (D.map (origin σ)).f 0
    ((D.obj (point (σ default))).iCycles 0 (z (σ default)))
  let b := free (n := 0) (E := deg D 0) y
  refine ⟨b, ?_, ?_⟩
  · apply free_ext (n := 0)
    intro σ
    change (D.obj (Over.mk σ)).d 0 (-1) (b.app _ (gen (𝟙 (Δ 0)))) = 0
    unfold b
    rw [free_id]
    unfold y
    rw [← ModuleCat.comp_apply, Hom.comm, ModuleCat.comp_apply, ← ModuleCat.comp_apply ((D.obj (point (σ default))).iCycles 0),
      iCycles_d]
    simp
  · intro x
    apply gen_ext (Y := pt) (n := 0)
    intro s
    have hs : s = terminal := by ext
    subst s
    let σ := terminal ≫ (point x).hom
    have iden : origin σ ≫ simplexArrow (T := point x) terminal = 𝟙 (point x) := by
      apply Over.OverMorphism.ext
      ext; rfl
    have hb : b.app (point x) (gen terminal) = (D.obj (point x)).iCycles 0 (z x) := by
      unfold b
      change extendAt (E := deg D 0) y _ _ = _
      rw [extendAt_gen]
      unfold y
      change (D.map (simplexArrow (T := point x) terminal)).f 0
        ((D.map (origin σ)).f 0 _) = _
      erw [← ModuleCat.comp_apply, ← comp_f, ← D.map_comp, iden, D.map_id]
      rfl
    simp only [ModuleCat.comp_apply]
    erw [hb, ← hz x, ← ModuleCat.comp_apply, ← homology_π_ι, ModuleCat.comp_apply]

lemma edge :
    (sing.obj (Δ.{u} 1)).d 1 0 (gen (𝟙 (Δ 1))) =
      gen (terminal ≫ vertex 0) - gen (terminal ≫ vertex 1) := by
  have ev (i : Fin 2) : terminal.{u} ≫ vertex i =
      SimplexCategory.toTop.map (SimplexCategory.δ i) := by
    change terminal ≫ center ≫ _ = _
    rw [← Category.assoc, center_left, Category.id_comp]
  rw [ev, ev]
  let s : Simplex (Δ.{u} 1) 1 := ULift.up (𝟙 _)
  have e := ConcreteCategory.congr_hom (ordinary_boundary ℤ ℤ (Δ.{u} 1) 0)
    (Finsupp.single s 1)
  simp only [ModuleCat.comp_apply] at e
  have h : boundary ℤ ℤ (Δ.{u} 1) 0 (Finsupp.single s 1) =
      Finsupp.single (face 0 s) 1 - Finsupp.single (face 1 s) 1 := by
    simp [boundary_single, Fin.sum_univ_two, sub_eq_add_neg]
  apply (ModuleCat.mono_iff_injective (ordinaryNonnegativeIso ℤ ℤ (Δ.{u} 1) 0).hom).mp inferInstance
  refine e.trans (h.trans ?_)
  unfold gen
  rw [map_sub]
  erw [Iso.inv_hom_id_apply, Iso.inv_hom_id_apply]
  rfl

lemma start (a : Data D) (ha : Compatible a)
    (b : deg (S X) 0 ⟶ deg D 0)
    (hb : ∀ x : X, b.app (point x) ≫ (D.obj (point x)).pOpcycles 0 =
        classMap pt ≫ a x ≫ (D.obj (point x)).homologyι 0) :
    ∃ c : deg (S X) 1 ⟶ deg D 1, c ≫ diff D 1 0 = diff (S X) 1 0 ≫ b := by
  apply fill (n := 1) (j := 0)
  intro σ
  let T := Over.mk σ
  let K := D.obj T
  have v (i : Fin 2) :
      (b.app T ≫ K.pOpcycles 0) (gen (terminal ≫ vertex i)) =
      (classMap pt ≫ (a (σ (vertex i PUnit.unit)) ≫
        homologyMap (D.map (inclusion σ i)) 0) ≫ K.homologyι 0) (gen terminal) := by
    let f := inclusion σ i
    have hn : (sing.map (vertex i)).f 0 ≫ b.app T =
        b.app (point (σ (vertex i PUnit.unit))) ≫ (D.map f).f 0 := b.naturality f
    erw [← gen_map, ← ModuleCat.comp_apply, ← Category.assoc, hn, Category.assoc]
    erw [← p_opcyclesMap, ← Category.assoc, hb]
    simp only [Category.assoc]
    erw [homologyι_naturality]
    rfl
  rw [NatTrans.comp_app, Category.assoc]
  change ((sing.obj (Δ 1)).d 1 0 ≫ b.app T ≫ K.pOpcycles 0) (gen (𝟙 (Δ 1))) = 0
  erw [ModuleCat.comp_apply, edge, map_sub, v 0, v 1, ha σ, sub_self]

def Stage (D : Over X ⥤ Ch.{u}) (n : ℕ) :=
  { b : deg (S X) n ⟶ deg D n //
    ∃ c : deg (S X) (n+1 : ℕ) ⟶ deg D (n+1 : ℕ),
      c ≫ diff D (n+1 : ℕ) n = diff (S X) (n+1 : ℕ) n ≫ b }

def step (hD : Acyclic D) (n : ℕ) (b : Stage D n) : Stage D (n+1) := by
  refine ⟨b.property.choose, ?_⟩
  apply fillPos hD (j := (↑(n+1 : ℕ))) (by omega)
  have e := b.property.choose_spec
  rw [show (↑(n+1 : ℕ) : ℤ) - 1 = n by omega, Category.assoc, e, dd_assoc, zero_comp]

def stages (hD : Acyclic D) (b : Stage D 0) : ∀ n, Stage D n :=
  Nat.rec b (step hD)

def components (hD : Acyclic D) (b : Stage D 0) :
    ∀ i : ℤ, deg (S X) i ⟶ deg D i := fun i => match i with
  | .ofNat n => (stages hD b n).val
  | .negSucc _ => 0

def assemble (hD : Acyclic D) (b : Stage D 0) (hz : b.val ≫ diff D 0 (-1) = 0) :
    S X ⟶ D where
  app T := {
    f := fun i => (components hD b i).app T
    comm' := by
      intro i j hij
      change j + 1 = i at hij
      subst i
      cases j with
      | ofNat n => exact NatTrans.congr_app (stages hD b n).property.choose_spec T
      | negSucc n =>
        cases n with
        | zero =>
          refine (show b.val.app T ≫ (D.obj T).d 0 (-1) = 0 from NatTrans.congr_app hz T).trans ?_
          exact comp_zero.symm
        | succ n => exact (ordinary_negative_chains ℤ ℤ T.left _ (by omega)).eq_of_src _ _
  }
  naturality T U f := by
    apply HomologicalComplex.Hom.ext
    funext i
    exact (components hD b i).naturality f

lemma induced {A B : Ch.{u}} (f : A ⟶ B) (i : ℤ) :
    A.homologyπ i ≫ homologyMap f i ≫ B.homologyι i =
      A.iCycles i ≫ f.f i ≫ B.pOpcycles i := by
  rw [homologyπ_naturality_assoc, homology_π_ι, cyclesMap_i_assoc]

theorem existence : Spec.existence.{u} := by
  intro X D hD a ha
  obtain ⟨b,hz,hb⟩ := initial a
  let b₀ : Stage D 0 := ⟨b,start a ha b hb⟩
  let F := assemble hD b₀ hz
  refine ⟨F, fun x => ?_⟩
  apply (cancel_mono ((D.obj (point x)).homologyι 0)).mp
  apply (cancel_epi (((S X).obj (point x)).homologyπ 0)).mp
  rw [induced]
  change (sing.obj pt).iCycles 0 ≫ b.app (point x) ≫ _ =
    (sing.obj pt).homologyπ 0 ≫ a x ≫ _
  rw [hb, ← Category.assoc, classMap_eq]

def part (F : S X ⟶ D) (i : ℤ) : deg (S X) i ⟶ deg D i where
  app T := (F.app T).f i
  naturality _ _ f := congrArg (fun g => g.f i) (F.naturality f)

lemma part_comm (F : S X ⟶ D) (i j : ℤ) :
    part F i ≫ diff D i j = diff (S X) i j ≫ part F j := by
  ext T : 2
  exact (F.app T).comm i j

lemma nullStart (F : S X ⟶ D) (h : ∀ x : X, homologyMap (F.app (point x)) 0 = 0) :
    ∃ b : deg (S X) 0 ⟶ deg D 1, b ≫ diff D 1 0 = part F 0 := by
  apply fill (n := 0) (j := 0)
  intro σ
  let x := σ default
  let f := origin σ
  let T := Over.mk σ
  have e : (F.app (point x)).f 0 ≫ (D.obj (point x)).pOpcycles 0 = 0 := by
    have inst : IsIso ((sing.obj pt.{u}).iCycles 0) :=
      (sing.obj pt).isIso_iCycles 0 (-1) (ComplexShape.next_eq' _ (by decide))
        (ordinary_boundary_zero ℤ ℤ pt _)
    apply (cancel_epi ((sing.obj pt).iCycles 0)).mp
    exact (induced (F.app (point x)) 0).symm.trans (by rw [h,zero_comp,comp_zero,comp_zero])
  have nat : (sing.map center).f 0 ≫ (F.app T).f 0 =
      (F.app (point x)).f 0 ≫ (D.map f).f 0 := (part F 0).naturality f
  change ((F.app T).f 0 ≫ (D.obj T).pOpcycles 0) (gen (𝟙 (Δ 0))) = 0
  erw [← center_left, ← gen_map, ← ModuleCat.comp_apply, ← Category.assoc, nat,
    Category.assoc, ← p_opcyclesMap, ← Category.assoc, e, zero_comp]
  rfl

open Preadditive

/-- The homotopy equation in any prescribed degree. Only the two
adjacent components are needed to compare induced homology maps. -/
lemma nullDegree (hD : Acyclic D) (F : S X ⟶ D)
    (h : ∀ x : X, homologyMap (F.app (point x)) 0 = 0) (n : ℕ) :
    ∃ (l : deg (S X) ((n : ℤ)-1) ⟶ deg D n)
      (b : deg (S X) n ⟶ deg D ((n : ℤ)+1)),
      b ≫ diff D ((n : ℤ)+1) n =
        part F n - diff (S X) n ((n : ℤ)-1) ≫ l := by
  induction n with
  | zero =>
    obtain ⟨b,hb⟩ := nullStart F h
    refine ⟨0,b,?_⟩
    rw [comp_zero, sub_zero]
    exact hb
  | succ n ih =>
    obtain ⟨l,b,hb⟩ := ih
    rw [Nat.cast_succ, add_sub_cancel_right]
    refine ⟨b, ?_⟩
    apply fillPos (n := n+1) hD (by omega)
    rw [add_sub_cancel_right, sub_comp, part_comm, Category.assoc, hb, comp_sub,
      dd_assoc, zero_comp, sub_zero, sub_self]

lemma nullHomology (hD : Acyclic D) (F : S X ⟶ D)
    (h : ∀ x : X, homologyMap (F.app (point x)) 0 = 0) (T : Over X) (i : ℤ) :
    homologyMap (F.app T) i = 0 := by
  by_cases hi : 0 ≤ i
  · obtain ⟨n,rfl⟩ := Int.eq_ofNat_of_zero_le hi
    obtain ⟨l,b,hb⟩ := nullDegree hD F h n
    let B : ((S X).obj T).X n ⟶ (D.obj T).X ((n : ℤ)+1) := b.app T
    let L : ((S X).obj T).X ((n : ℤ)-1) ⟶ (D.obj T).X n := l.app T
    have eq : (F.app T).f n = B ≫ (D.obj T).d ((n : ℤ)+1) n +
        ((S X).obj T).d n ((n : ℤ)-1) ≫ L := by
      exact NatTrans.congr_app (eq_sub_iff_add_eq.mp hb).symm T
    apply (cancel_mono ((D.obj T).homologyι n)).mp
    apply (cancel_epi (((S X).obj T).homologyπ n)).mp
    rw [induced, eq, add_comp, comp_add, Category.assoc, d_pOpcycles, comp_zero,
      comp_zero, zero_add, Category.assoc, iCycles_d_assoc, zero_comp, zero_comp, comp_zero]
  · exact (ordinary_negative_homology ℤ ℤ T.left i (by omega)).eq_of_src _ _

theorem uniqueness : Spec.uniqueness.{u} := by
  intro X D hD F G h T i
  have hz : ∀ x : X, homologyMap ((F-G).app (point x)) 0 = 0 := by
    intro x
    change homologyMap (F.app (point x) - G.app (point x)) 0 = 0
    rw [homologyMap_sub, h, sub_self]
  have e := nullHomology hD (F-G) hz T i
  change homologyMap (F.app T - G.app T) i = 0 at e
  rwa [homologyMap_sub, sub_eq_zero] at e

end IndexGeometry.TOP08.ThomAcyclicModels
