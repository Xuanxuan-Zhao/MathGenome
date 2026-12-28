import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.BCellCoh
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Common.CellComparison
import Mathlib.Algebra.Homology.Embedding.ExtendHomotopy
noncomputable section
open CategoryTheory HomologicalComplex
open P202.Cellular P202Specs.RelativeSingularChains P202Specs.CellularChains
open P202Specs.SingularChains P202Specs.CohomologyPairs
open JointTopology.CellQuotients JointTopology.CellChains JointTopology.CellComparison
open P202Specs.RelativeFundamentalClass.Triple
universe v w
namespace JointTopology.BCellCoh
variable {X Y : Type w} [TopologicalSpace X] [TopologicalSpace Y]
  [CWStructure X] [CWStructure Y] (A : Subcomplex X) (B : Subcomplex Y)
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

lemma embedding_eq (n : ℕ) : (degreeEmbedding 0).f n = (n : ℤ) := by
  change (0 : ℤ) + n = n
  omega

lemma negative (K : ChainComplex (ModuleCat.{w} ℤ) ℕ) (j : ℤ) (h : j < 0) :
    Limits.IsZero ((K.extend (degreeEmbedding 0)).X j) := by
  apply isZero_extend_X
  intro i
  rw [embedding_eq]
  omega

def component : ∀ j : ℤ, (chains A).X j ≅ ((Sing A).extend (degreeEmbedding 0)).X j
  | .ofNat n => deg A n ≪≫ (atNat (Sing A) n).symm
  | .negSucc n =>
    (P202.RelativeSingularChains.ordinary_negative ℤ ℤ (total A) _ (by omega)).1.iso
      (negative _ _ (by omega))

lemma component_comm (i j : ℤ) (h : (ComplexShape.down ℤ).Rel i j) :
    (component A i).hom ≫ ((Sing A).extend (degreeEmbedding 0)).d i j =
      (chains A).d i j ≫ (component A j).hom := by
  by_cases hj : j < 0
  · exact (negative _ _ hj).eq_of_tgt _ _
  obtain ⟨n,rfl⟩ := Int.eq_ofNat_of_zero_le (le_of_not_gt hj)
  have hi : i = ((n+1 : ℕ) : ℤ) := by simp at h; omega
  clear h
  subst i
  rw [extend_d_eq _ _ (embedding_eq (n+1)) (embedding_eq n)]
  change ((deg A (n+1)).hom ≫ (atNat (Sing A) (n+1)).inv) ≫
    (atNat (Sing A) (n+1)).hom ≫ _ ≫ (atNat (Sing A) n).inv =
      _ ≫ (deg A n).hom ≫ (atNat (Sing A) n).inv
  rw [Category.assoc,Iso.inv_hom_id_assoc,← Category.assoc,degreeComm,Category.assoc]

theorem models : Expected.models.{w} := by
  intro X _ _ A
  obtain ⟨p⟩ := (existsComparison (trivialAction A)).1
  exact ⟨p,(Hom.isoOfComponents (component A) (component_comm A)).symm,fun _ => rfl⟩

variable {A B}
def equivalence (m : Model A) : HomotopyEquiv (cells A) (chains A) :=
  let e : HomotopyEquiv (cells A) ((Sing A).extend (degreeEmbedding 0)) :=
    { hom := extendMap m.p.e.hom (degreeEmbedding 0)
      inv := extendMap m.p.e.inv (degreeEmbedding 0)
      homotopyHomInvId := by simpa using m.p.e.homotopyHomInvId.extend (degreeEmbedding 0)
      homotopyInvHomId := by simpa using m.p.e.homotopyInvHomId.extend (degreeEmbedding 0) }
  e.trans (HomotopyEquiv.ofIso m.bridge)

variable {C D : ChainComplex (ModuleCat.{w} ℤ) ℤ}
lemma dualIso (e : HomotopyEquiv C D) (M : Type v) [AddCommGroup M] (q : ℤ) :
    IsIso (homologyMap (pull M e.hom) q) := by
  let eo : HomotopyEquiv D.op C.op :=
    { hom := (opFunctor _ _).map e.hom.op
      inv := (opFunctor _ _).map e.inv.op
      homotopyHomInvId := by simpa using e.homotopyInvHomId.op
      homotopyInvHomId := by simpa using e.homotopyHomInvId.op }
  exact ((dualFunctor ℤ M).mapHomotopyEquiv eo).toHomologyIso q |>.isIso_hom

theorem isomorphism : Expected.isomorphism.{v,w} := by
  intro X _ _ A m
  exact ⟨⟨equivalence m,rfl⟩,fun M _ q => dualIso (equivalence m) M q⟩

lemma bridge_natural (m : Model A) (k : Model B) (f : CellularMap X Y)
    (h : Set.MapsTo f.map A.carrier B.carrier) :
    m.bridge.hom ≫ rel.map (onTotal A B f h) =
    extendMap (push A B f h) (degreeEmbedding 0) ≫ k.bridge.hom := by
  apply HomologicalComplex.Hom.ext
  funext j
  by_cases hj : j < 0
  · exact (negative _ _ hj).eq_of_src _ _
  obtain ⟨n,rfl⟩ := Int.eq_ofNat_of_zero_le (le_of_not_gt hj)
  rw [comp_f,comp_f,m.agrees,k.agrees,extendMap_f _ _ (embedding_eq n)]
  change _ = ((atNat (Sing A) n).hom ≫ (push A B f h).f n ≫
    (atNat (Sing B) n).inv) ≫ _
  rw [Category.assoc,Category.assoc,Category.assoc,Iso.inv_hom_id_assoc]
  rw [← cancel_mono (ordinaryDegreeIso ℤ ℤ (total B) n).hom]
  simp only [Category.assoc,Iso.inv_hom_id,Category.comp_id]
  have H := P202.MayerVietoris.ordinaryDegreeIso_naturality ℤ (onTotal A B f h) n
  change (rel.map (onTotal A B f h)).f (n : ℤ) ≫ _ = _ ≫ (push A B f h).f n at H
  rw [H,Iso.inv_hom_id_assoc]

lemma dual_square {C' D' : ChainComplex (ModuleCat.{w} ℤ) ℤ}
    (a : C ⟶ D) (b : C' ⟶ D') (s : D ⟶ D') (t : C ⟶ C')
    (H : Homotopy (a ≫ s) (t ≫ b))
    (M N : Type v) [AddCommGroup M] [AddCommGroup N] (g : M →ₗ[ℤ] N) (q : ℤ) :
    let change := P202Specs.UniversalCoefficientsCohomology.coefficientMap ℤ M N
    homologyMap (pull M s ≫ change D g) q ≫ homologyMap (pull N a) q =
      homologyMap (pull M b) q ≫ homologyMap (pull M t ≫ change C g) q := by
  intro change
  have comm : change D g ≫ pull N a = pull M a ≫ change C g := by
    apply HomologicalComplex.Hom.ext
    funext i
    apply ModuleCat.hom_ext
    ext x
    rfl
  rw [← homologyMap_comp,← homologyMap_comp,Category.assoc,comm,
    ← Category.assoc,← Category.assoc (pull M b)]
  unfold pull
  rw [← Functor.map_comp,← Functor.map_comp,← op_comp,← op_comp]
  exact (((dualFunctor ℤ M).mapHomotopy H.op).compRight (change C g)).homologyMap_eq q

theorem natural : Expected.natural.{v,w} := by
  intro X Y _ _ _ _ A B m k f h
  obtain ⟨F,hF,K,_⟩ := CellComparison.naturality (trivialAction A) (trivialAction B)
    m.p k.p (MonoidHom.id _) f h (fun _ _ => rfl)
  refine ⟨F,hF,fun M N _ _ g q => dual_square _ _ _ _ ?_ M N g q⟩
  unfold compare
  rw [Category.assoc,bridge_natural m k f h]
  simpa only [extendMap_comp,Category.assoc] using
    (K.extend (degreeEmbedding 0)).compRight k.bridge.hom

lemma compare_degree (m : Model A) (n : ℕ) :
    (atNat (CCell A) n).inv ≫ (compare m).f (n : ℤ) =
      m.p.e.hom.f n ≫ (deg A n).inv := by
  unfold compare
  rw [comp_f,m.agrees,extendMap_f _ _ (embedding_eq n)]
  change (atNat (CCell A) n).inv ≫ ((atNat (CCell A) n).hom ≫
    m.p.e.hom.f n ≫ (atNat (Sing A) n).inv) ≫ (atNat (Sing A) n).hom ≫ (deg A n).inv = _
  simp only [Category.assoc,Iso.inv_hom_id_assoc]

theorem disks : Expected.disks.{v,w} := by
  intro X _ _ A m M _ n a b hab c z
  obtain ⟨t,ht,hπ⟩ := filteredOp m.p.filtered n
  have eq : (atNat (CCell A) n).inv ≫ (compare m).f (n : ℤ) =
      t ≫ (unionMap A n).f (n : ℤ) := by
    rw [compare_degree,ht,into,Category.assoc,Category.assoc,Iso.hom_inv_id,Category.comp_id]
  let d := rel.map (diskMap A n c)
  change a (((atNat (CCell A) n).inv ≫ (compare m).f (n : ℤ))
    (homologyMap d (n : ℤ) z)) = _
  rw [eq]
  change a ((rel.map (toUnion A (n+1))).f (n : ℤ) (t (homologyMap d (n : ℤ) z))) = _
  rw [hab]
  apply congrArg b
  change (homologyMap d (n : ℤ) ≫ t ≫ (pr A n).f (n : ℤ) ≫
    (L A n).pOpcycles (n : ℤ)) z = _
  rw [hπ]
  exact congrArg (fun f : (rel.obj (referenceDiskPair.{w} n)).homology (n : ℤ) ⟶
    (rel.obj (layer A n)).opcycles (n : ℤ) => f z) (homologyι_naturality d (n : ℤ))
end JointTopology.BCellCoh
