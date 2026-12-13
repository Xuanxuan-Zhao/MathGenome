import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.GitData
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.GroupData
import MathGenome.Internal.LinearAlgebraicGroups.LinearAlgebraicGroups.Affine.HopfAlgebras

open AlgebraicGeometry CategoryTheory CartesianMonoidalCategory Opposite
open LinearAlgebraicGroups WithConv RepTheorySurvey.Invariants.Specs
open MonObj GrpObj ModObj
open scoped TensorProduct CategoryTheory.Obj
universe u
noncomputable section
namespace GeoVolumeTwo.GitData
open GIT
abbrev representation := @GIT.representation.{u}
abbrev algebraAction := @GIT.algebraAction.{u}
abbrev fixedSpace := @GIT.fixedSpace.{u}
abbrev fixedRing := @GIT.fixedRing.{u}
abbrev linearlyReductive := @GIT.linearlyReductive.{u}
abbrev smoothAffineGroup := @GIT.smoothAffineGroup.{u}
abbrev invariantMap := @GIT.invariantMap.{u}
abbrev invariantSet := @GIT.invariantSet.{u}
abbrev invariantSheaf := @GIT.invariantSheaf.{u}
abbrev goodQuotient := @GIT.goodQuotient.{u}
abbrev orbit := @GIT.orbit.{u}
abbrev stabilizer := @GIT.stabilizer.{u}
theorem coordinates : ∀ {k : Type u} [Field k] (G : Grp (SchemeOver k))
    (X : SchemeOver k), IsAffine G.X.left → IsAffine X.left →
    (∃ H : HopfAlgebraCategory k, Nonempty (convolutionPoints H ≅ (groupPointsFunctor k).obj G)) ∧
    ∃ A : TestAlgebra k, Nonempty ((testSpec k).obj (op A) ≅ X) := by
  intro k _ G X hG hX
  obtain ⟨H, ⟨e⟩⟩ := (essImage_hopfSpec (G := G)).mpr hG
  obtain ⟨A, ⟨i⟩⟩ := (essImage_algSpec (G := X)).mpr hX
  exact ⟨⟨H.unop, ⟨hopfSpecPointIso H.unop ≪≫ (groupPointsFunctor k).mapIso e⟩⟩,
    ⟨A.unop, ⟨i⟩⟩⟩

variable {k : Type u} [Field k] {G : Grp (SchemeOver k)}
  {X : SchemeOver k} {H : HopfAlgebraCategory k} {A R D : TestAlgebra k}
  (e : convolutionPoints H ≅ (groupPointsFunctor k).obj G)
  (i : (testSpec k).obj (op A) ≅ X)

private def gp (g : H →ₐ[k] R) : Points G.X R := e.hom.app R (toConv g)

private lemma pt_bij (R : TestAlgebra k) :
    Function.Bijective (fun x : A →ₐ[k] R => point i (D := R) x) := by
  have : (testSpec k).Faithful := algSpec.instFaithful
  have : (testSpec k).Full := algSpec.instFull
  constructor
  · intro x y h
    have h' := (testSpec k).map_injective ((cancel_mono i.hom).mp h)
    exact congrArg (fun f : op R ⟶ op A => f.unop.hom) h'
  · intro y
    obtain ⟨f,hf⟩ := (testSpec k).map_surjective (y ≫ i.inv)
    refine ⟨f.unop.hom, ?_⟩
    change (testSpec k).map f ≫ i.hom = _
    rw [hf, Category.assoc, i.inv_hom_id, Category.comp_id]

private lemma pt_nat (x : A →ₐ[k] R) (f : R →ₐ[k] D) :
    point i (D := D) (f.comp x) = mapPoints (CommAlgCat.ofHom f) (point i (D := R) x) := by
  change (testSpec k).map ((CommAlgCat.ofHom f).op ≫ (CommAlgCat.ofHom x).op) ≫ i.hom = _
  rw [Functor.map_comp, Category.assoc]
  rfl

private lemma gp_nat (g : H →ₐ[k] R) (f : R →ₐ[k] D) :
    gp e (R := D) (f.comp g) = mapPoints (CommAlgCat.ofHom f) (gp e (R := R) g) := by
  exact DFunLike.congr_fun (congrArg GrpCat.Hom.hom (e.hom.naturality (CommAlgCat.ofHom f))) (toConv g)


open Algebra.TensorProduct in
private lemma pair_left (x : A →ₐ[k] R) (g : H →ₐ[k] R) :
    (pair (H := H) x g).comp includeLeft = x := by
  ext a
  simp [pair]

open Algebra.TensorProduct in
private lemma pair_right (x : A →ₐ[k] R) (g : H →ₐ[k] R) :
    (pair (H := H) x g).comp includeRight = g := by
  ext a
  simp [pair]

private def Realizes (ρ : A →ₐ[k] A ⊗[k] H) (e : convolutionPoints H ≅ (groupPointsFunctor k).obj G)
    (i : (testSpec k).obj (op A) ≅ X) [ModObj G.X X] : Prop :=
  ∀ (R : TestAlgebra k) (x : A →ₐ[k] R) (g : H →ₐ[k] R),
    point i (D := R) ((pair (H := H) x g).comp ρ) =
      lift (point i (D := R) x) (gp e (R := R) g) ≫ rightMap G.X X

include e i in
private lemma universal [ModObj G.X X] : ∃ ρ, Realizes ρ e i := by
  let B := CommAlgCat.of k (A ⊗[k] H)
  let a : A →ₐ[k] B := Algebra.TensorProduct.includeLeft
  let b : H →ₐ[k] B := Algebra.TensorProduct.includeRight
  obtain ⟨ρ,hρ⟩ := (pt_bij i B).surjective
    (lift (point i (D := B) a) (gp e (R := B) b) ≫ rightMap G.X X)
  refine ⟨ρ, ?_⟩
  intro R x g
  let f : B →ₐ[k] R := pair (H := H) x g
  dsimp only at hρ
  rw [pt_nat i (R := B) (D := R) ρ f, hρ]
  have ha := pt_nat i (R := B) (D := R) a f
  have hb := gp_nat e (R := B) (D := R) b f
  rw [show f.comp a = x from pair_left (A := A) (H := H) (R := R) x g] at ha
  rw [show f.comp b = g from pair_right (A := A) (H := H) (R := R) x g] at hb
  rw [ha,hb]
  exact comp_lift_assoc _ _ _ _

variable [ModObj G.X X] {e i} {ρ : A →ₐ[k] A ⊗[k] H}

private lemma action_mul (hρ : Realizes ρ e i) (R : TestAlgebra k)
    (x : A →ₐ[k] R) (g h : H →ₐ[k] R) :
    (pair (H := H) ((pair (H := H) x g).comp ρ) h).comp ρ =
      (pair (H := H) x (toConv g * toConv h).ofConv).comp ρ := by
  apply (pt_bij i R).injective
  dsimp only
  rw [hρ R, hρ R, hρ R]
  have hm : gp e (R := R) (toConv g * toConv h).ofConv =
      gp e (R := R) g * gp e (R := R) h :=
    (e.hom.app R).hom.map_mul (toConv g) (toConv h)
  rw [hm]
  exact (GroupData.actionLaws G.X X _ (point i (D := R) x)
    (gp e (R := R) g) (gp e (R := R) h)).2.2.2.2

private lemma action_one (hρ : Realizes ρ e i) (a : A) :
    TensorProduct.rid k A ((Coalgebra.counit (R := k) (A := H)).lTensor A (ρ a)) = a := by
  let c := (1 : WithConv (H →ₐ[k] A)).ofConv
  have hc : gp e (R := A) c = 1 := (e.hom.app A).hom.map_one
  have ht : (pair (H := H) (AlgHom.id k A) c).comp ρ = AlgHom.id k A := by
    apply (pt_bij i A).injective
    dsimp only
    rw [hρ A, hc]
    exact (GroupData.actionLaws G.X X _ (point i (D := A) (AlgHom.id k A)) 1 1).2.2.2.1
  have aux (z : A ⊗[k] H) :
      TensorProduct.rid k A ((Coalgebra.counit (R := k) (A := H)).lTensor A z) =
        pair (H := H) (AlgHom.id k A) c z := by
    induction z using TensorProduct.inductionOn with
    | add _ _ hz hw => simp [hz,hw]
    | tmul v w =>
      rw [LinearMap.lTensor_tmul, TensorProduct.rid_tmul, Algebra.smul_def, mul_comm]
      rfl
  exact (aux (ρ a)).trans (DFunLike.congr_fun ht a)

open Algebra.TensorProduct in
private lemma action_assoc (hρ : Realizes ρ e i) (a : A) :
    TensorProduct.assoc k A H H (ρ.toLinearMap.rTensor H (ρ a)) =
      (Coalgebra.comul (R := k) (A := H)).lTensor A (ρ a) := by
  let B := A ⊗[k] (H ⊗[k] H)
  let x : A →ₐ[k] B := includeLeft
  let j : H ⊗[k] H →ₐ[k] B := includeRight
  let g : H →ₐ[k] B := j.comp includeLeft
  let h : H →ₐ[k] B := j.comp includeRight
  have conv (z : H ⊗[k] H) : pair (H := H) g h z = j z := by
    induction z using TensorProduct.inductionOn with
    | tmul u v =>
      change j (u ⊗ₜ[k] 1) * j (1 ⊗ₜ[k] v) = _
      rw [← map_mul, tmul_mul_tmul, _root_.mul_one, _root_.one_mul]
    | add _ _ hu hv => simp [hu,hv]
  have lhs (z : A ⊗[k] H) (w : H) :
      TensorProduct.assoc k A H H (z ⊗ₜ[k] w) = pair (H := H) x g z * h w := by
    induction z using TensorProduct.inductionOn with
    | tmul u v =>
      change u ⊗ₜ[k] (v ⊗ₜ[k] w) =
        (u ⊗ₜ[k] (1 : H ⊗[k] H)) * (1 ⊗ₜ[k] (v ⊗ₜ[k] 1)) * (1 ⊗ₜ[k] (1 ⊗ₜ[k] w))
      simp only [tmul_mul_tmul, _root_.one_mul, _root_.mul_one]
    | add _ _ hu hv => simp [TensorProduct.add_tmul,hu,hv,add_mul]
  have l (z : A ⊗[k] H) :
      TensorProduct.assoc k A H H (ρ.toLinearMap.rTensor H z) =
        pair (H := H) ((pair (H := H) x g).comp ρ) h z := by
    induction z using TensorProduct.inductionOn with
    | tmul u v => rw [LinearMap.rTensor_tmul]; exact lhs (ρ u) v
    | add _ _ hu hv => simp [hu,hv]
  have r (z : A ⊗[k] H) :
      (Coalgebra.comul (R := k) (A := H)).lTensor A z =
        pair (H := H) x (toConv g * toConv h).ofConv z := by
    induction z using TensorProduct.inductionOn with
    | tmul u v =>
      rw [LinearMap.lTensor_tmul]
      change _ = x u * pair (H := H) g h (Coalgebra.comul (R := k) v)
      rw [conv]
      change _ = (u ⊗ₜ[k] (1 : H ⊗[k] H)) * ((1 : A) ⊗ₜ[k] Coalgebra.comul (R := k) v)
      rw [tmul_mul_tmul,_root_.mul_one,_root_.one_mul]
    | add _ _ hu hv => simp [hu,hv]
  rw [l,r]
  exact DFunLike.congr_fun (action_mul hρ (CommAlgCat.of k B) x g h) a

open MonoidalCategory in
private lemma change_left (G : Grp (SchemeOver k)) (X : SchemeOver k) [ModObj G.X X]
    (K : Type u) [Field K] [Algebra k K] (R : TestAlgebra K) :
    let F := LinearAlgebraicGroups.baseChange k K
    letI := changeGroup G.X (fieldSpecMap k K)
    letI := changeAction G.X X (fieldSpecMap k K)
    ∀ (y : Points (F.obj X) R) (h : Points (F.obj G.X) R),
      baseChangePoint k K X R (lift h y ≫ leftMap (F.obj G.X) (F.obj X)) =
        lift (baseChangePoint k K G.X R h) (baseChangePoint k K X R y) ≫ leftMap G.X X := by
  intro F y h
  let t : Points (F.obj (G.X ⊗ X)) R := lift h y ≫ Functor.LaxMonoidal.μ F G.X X
  have ht : baseChangePoint k K (G.X ⊗ X) R t =
      lift (baseChangePoint k K G.X R h) (baseChangePoint k K X R y) := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [← baseChangePointsSchemeNaturality k K (fst G.X X) R t, lift_fst]
      unfold t
      rw [Category.assoc, Functor.Monoidal.μ_fst, lift_fst]
    · rw [← baseChangePointsSchemeNaturality k K (snd G.X X) R t, lift_snd]
      unfold t
      rw [Category.assoc, Functor.Monoidal.μ_snd, lift_snd]
  change baseChangePoint k K X R (lift h y ≫
    Functor.LaxMonoidal.μ F G.X X ≫ F.map (leftMap G.X X)) = _
  rw [← Category.assoc]
  change baseChangePoint k K X R (t ≫ F.map (leftMap G.X X)) = _
  rw [baseChangePointsSchemeNaturality,ht]

theorem affineCoaction : ∀ {k : Type u} [Field k] (G : Grp (SchemeOver k))
    (X : SchemeOver k) [ModObj G.X X] (H : HopfAlgebraCategory k) (A : TestAlgebra k)
    (e : convolutionPoints H ≅ (groupPointsFunctor k).obj G)
    (i : (testSpec k).obj (op A) ≅ X),
    ∃ ρ : RationalAlgebraAction H A,
      (∀ (R : TestAlgebra k) (x : A →ₐ[k] R) (g : H →ₐ[k] R),
        point i (D := R) ((pair (H := H) x g).comp ρ.coaction) =
          lift (point i (D := R) x) (e.hom.app R (toConv g)) ≫ rightMap G.X X) ∧
      ∀ (K : Type u) [Field K] [Algebra k K] (R : TestAlgebra K),
        let D := (restrictTestAlgebra k K).obj R
        let F := LinearAlgebraicGroups.baseChange k K
        letI := changeGroup G.X (fieldSpecMap k K)
        letI := changeAction G.X X (fieldSpecMap k K)
        ∀ (x : A →ₐ[k] D) (g : H →ₐ[k] D)
          (y : Points (F.obj X) R) (h : Points (F.obj G.X) R),
          baseChangePoint k K X R y = point i (D := D) x →
          baseChangePoint k K G.X R h = e.hom.app D (toConv g) →
          baseChangePoint k K X R (lift y h ≫ rightMap (F.obj G.X) (F.obj X)) =
            point i (D := D) ((pair (H := H) x g).comp ρ.coaction) := by
  intro k _ G X _ H A e i
  obtain ⟨ρ,hρ⟩ := universal e i
  refine ⟨⟨ρ, action_assoc hρ, action_one hρ⟩, hρ, ?_⟩
  intro K _ _ R D F x g y h hx hg
  let : GrpObj (F.obj G.X) := changeGroup G.X (fieldSpecMap k K)
  let : ModObj (F.obj G.X) (F.obj X) := changeAction G.X X (fieldSpecMap k K)
  have hi : baseChangePoint k K G.X R h⁻¹ = (baseChangePoint k K G.X R h)⁻¹ :=
    map_inv (baseChangePointGroupEquiv K G R) h
  have hr := (GroupData.actionLaws (F.obj G.X) (F.obj X) _ y h h).2.2.1
  have hs := (GroupData.actionLaws G.X X _ (point i (D := D) x)
    (gp e (R := D) g) (gp e (R := D) g)).2.2.1
  dsimp only at hr hs ⊢
  rw [hr, change_left G X K R y h⁻¹, hi, hx, hg, hρ D, hs]
  rfl
end GeoVolumeTwo.GitData
