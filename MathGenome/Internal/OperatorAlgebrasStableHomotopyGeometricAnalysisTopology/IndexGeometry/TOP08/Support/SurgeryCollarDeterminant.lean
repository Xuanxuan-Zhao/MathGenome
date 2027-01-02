import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.SurgeryCollarDeterminant
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.NormalBundles

noncomputable section
namespace IndexGeometry.TOP08.Surgery.CollarDeterminant
open GEO12 TOP05.BordismSpec NormalMapSpec NormalSpec
variable {X : TopCat.{0}} {n d : ℕ} {A : Oriented X}
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1200000

/-- The height column is first in the ambient space and in the
outward-first tangent frame. -/
def heightFirst (ε : ℝ) (B : Square d) : Square (d+1) :=
  fun i j => Fin.cons (α := fun _ => V (d+1)) (Fin.cons ε (0 : V d))
    (fun k => Fin.cons 0 (fun l => B l k)) j i

lemma heightFirst_det (ε : ℝ) (B : Square d) :
    (heightFirst ε B).det = ε * B.det := by
  rw [Matrix.det_succ_column_zero,Fin.sum_univ_succ]
  have h : (heightFirst ε B).submatrix (0 : Fin (d+1)).succAbove Fin.succ = B := by
    ext i j
    simp [heightFirst,Matrix.submatrix_apply]
  rw [h]
  simp [heightFirst]

def endFrame (R : Representative n A) (x : R.M) (b : Frame R.M x) : Square R.b.ambient :=
  ordered (R.b.size x) (derivative R.M R.b.emb x) b
    (((blockFrame A R.b.extra (R.f x)).map (R.b.iso x).symm).reindex finSumFinEquiv)

/-- In the ordered stabilized end frame the outgoing determinant has the
given sign and the incoming determinant the opposite sign. -/
theorem endFrame_sign (R : Representative n A) (x : R.M) (b : Frame R.M x) (j : ℕ)
    (ε : ℝ) (hε : ε ≠ 0) :
    polarity (heightFirst ε (padded (endFrame R x b) (1 : Square j))).det =
      polarity ε * (R.o.sign x b * chartSign A (R.f x)) := by
  let _ := R.compact
  obtain ⟨E,hE⟩ := ((NormalBundles.ambient R.M).2 _ _ R.b.regular).2 x
  have h : (endFrame R x b).det ≠ 0 := NormalBundles.ord_nz _ _ E hE b _
  have hs : R.o.sign x b * chartSign A (R.f x) = polarity (endFrame R x b).det :=
    R.b.tangentFirst x b
  have hd : (padded (endFrame R x b) (1 : Square j)).det =
      (endFrame R x b).det := by
    have eq : (padded (endFrame R x b) (1 : Square j)).submatrix
        finSumFinEquiv finSumFinEquiv =
        Matrix.fromBlocks (endFrame R x b) 0 0 (1 : Square j) := by
      ext i k
      cases i <;> cases k <;> simp [Matrix.submatrix_apply,padded]
    rw [← Matrix.det_submatrix_equiv_self finSumFinEquiv,eq,Matrix.det_fromBlocks_zero₂₁]
    simp
  rw [heightFirst_det,hd,hs,NormalBundles.pol_mul hε h]

private lemma inv_id {e : StableIso A A} (h : IdentityTransport e) (x : X)
    (v : (stabilized A e.right).Fiber x) : HEq (e.iso.inv.linear x v) v := by
  have hh := h.2 x (e.iso.inv.linear x v)
  rw [e.iso.right x v] at hh
  exact hh.symm

private def basis (A : Oriented X) (j : ℕ) (y : X) :
    Fin ((A.bundle.part (A.bundle.rank y)).rank + j) → (stabilized A j).Fiber y :=
  (blockFrame A j y).reindex finSumFinEquiv

private lemma block_left (A : Oriented X) (y : X) (j : ℕ)
    (i : Fin (A.bundle.part (A.bundle.rank y)).rank) :
    basis A j y (Fin.castAdd j i) =
      block A j y (NormalSpec.frame A y i,0) := by
  unfold basis blockFrame
  erw [Module.Basis.reindex_apply, finSumFinEquiv_symm_apply_castAdd,
    Module.Basis.map_apply]
  apply congrArg (block A j y)
  exact Prod.ext (Module.Basis.prod_apply_inl_fst ..) (Module.Basis.prod_apply_inl_snd ..)

private lemma block_right (A : Oriented X) (y : X) (j : ℕ) (i : Fin j) :
    basis A j y
        (Fin.natAdd (A.bundle.part (A.bundle.rank y)).rank i) =
      block A j y (0,Pi.basisFun ℝ _ i) := by
  unfold basis blockFrame
  erw [Module.Basis.reindex_apply, finSumFinEquiv_symm_apply_natAdd,
    Module.Basis.map_apply]
  apply congrArg (block A j y)
  exact Prod.ext (Module.Basis.prod_apply_inr_fst ..) (Module.Basis.prod_apply_inr_snd ..)

private lemma std_left {e p : ℕ} (i : Fin e) :
    Pi.basisFun ℝ _ (Fin.castAdd p i) =
      Fin.append (Pi.basisFun ℝ _ i) (0 : V p) := by
  funext l
  cases l using Fin.addCases <;> simp [Pi.basisFun_apply, Pi.single_apply, Fin.ext_iff]
  omega

private lemma std_right {e p : ℕ} (i : Fin p) :
    Pi.basisFun ℝ _ (Fin.natAdd e i) =
      Fin.append (0 : V e) (Pi.basisFun ℝ _ i) := by
  funext l
  cases l using Fin.addCases <;> simp [Pi.basisFun_apply, Pi.single_apply, Fin.ext_iff]
  omega

private lemma det_compare {m a e p j J : ℕ} {y z : X}
    (hn : m = n) (hd : a+p = d) (hj : j = J) (hJ : e+p = J) (hy : y = z)
    (ha : a = m + ((A.bundle.part (A.bundle.rank z)).rank + e))
    (h : d+1 = (n+1) + ((A.bundle.part (A.bundle.rank y)).rank + j))
    (s : ℝ) (U : Fin m → V a) (G : (stabilized A e).Fiber z →ₗ[ℝ] V a)
    (D : Fin (n+1) → Ambient d) (L : (stabilized A j).Fiber y →ₗ[ℝ] Ambient d)
    (h0 : D 0 = (s,0))
    (ht : ∀ i, D (Fin.cast hn i).succ = (0, resize hd (Fin.append (U i) (0 : V p))))
    (hl : ∀ (v : A.bundle.Fiber z) (u : V e) (q : V p),
      ∃ f, HEq f (block A J z (v,resize hJ (Fin.append u q))) ∧
        L f = (0,resize hd (Fin.append (G (block A e z (v,u))) q))) :
    Matrix.det (fun i l : Fin (d+1) => Fin.append (fun k => flatten d (D k))
      (fun k => flatten d (L (basis A j y k)))
      (Fin.cast h l) i) =
    (heightFirst s (padded (fun i l : Fin a =>
      Fin.append U (fun k => G (basis A e z k))
        (Fin.cast ha l) i) (1 : Square p))).det := by
  subst n d j J y a
  let k := (A.bundle.part (A.bundle.rank z)).rank
  have liftEq (v : A.bundle.Fiber z) (u : V e) (q : V p) :
      L (block A (e+p) z (v,Fin.append u q)) =
        (0,Fin.append (G (block A e z (v,u))) q) := by
    obtain ⟨f,hf,he⟩ := hl v u q
    exact (congrArg L (eq_of_heq hf).symm).trans he
  have zeroEq : (0 : V (e+p)) = Fin.append (0 : V e) (0 : V p) := by
    funext l
    cases l using Fin.addCases <;> simp
  have liftBase (v : A.bundle.Fiber z) :
      L (block A (e+p) z (v,0)) =
        (0,Fin.append (G (block A e z (v,0))) (0 : V p)) := by
    simpa only [← zeroEq] using liftEq v 0 0
  apply congrArg Matrix.det
  ext i l
  unfold heightFirst padded
  cases l using Fin.cases with
  | zero =>
    rw [show Fin.cast h 0 = Fin.castAdd (k+(e+p)) (0 : Fin (m+1)) by rfl,
      Fin.append_left,h0]
    rfl
  | succ l =>
    rw [Fin.cons_succ]
    cases l using Fin.addCases with
    | left l =>
      simp only [Fin.append_left, Fin.cast_refl, id_eq]
      cases l using Fin.addCases with
      | left l =>
        rw [show Fin.cast h ((l.castAdd (k+e)).castAdd p).succ =
          l.succ.castAdd (k+(e+p)) by rfl, Fin.append_left]
        simp only [Fin.append_left]
        rw [show D l.succ = _ from ht l]
        rfl
      | right l =>
        simp only [Fin.append_right]
        cases l using Fin.addCases with
        | left l =>
          rw [show Fin.cast h ((Fin.natAdd m (l.castAdd e)).castAdd p).succ =
              Fin.natAdd (m+1) (l.castAdd (e+p)) by apply Fin.ext; simp; omega,
            Fin.append_right, block_left, block_left, liftBase]
          rfl
        | right l =>
          rw [show Fin.cast h ((Fin.natAdd m (Fin.natAdd k l)).castAdd p).succ =
              Fin.natAdd (m+1) (Fin.natAdd k (l.castAdd p)) by apply Fin.ext; simp; omega,
            Fin.append_right, block_right, block_right, std_left, liftEq]
          rfl
    | right l =>
      rw [show Fin.cast h (Fin.natAdd (m+(k+e)) l).succ =
          Fin.natAdd (m+1) (Fin.natAdd k (Fin.natAdd e l)) by apply Fin.ext; simp; omega,
        Fin.append_right, block_right, std_right, liftEq, Fin.append_right]
      have hz : block A e z (0,0) = 0 := map_zero _
      rw [hz, map_zero]
      have idcol : (fun i => (1 : Square p) i l) = Pi.basisFun ℝ _ l := by
        funext i
        simp [Matrix.one_apply,Pi.single_apply,eq_comm]
      rw [idcol]
      rfl

theorem product_sign : productSignType := by
  intro X n A T R t c hc x b r hr hw w hw' s hs D h0 ht
  obtain ⟨u,hu,hy,_,hl⟩ := c.product r hr hw x
  have he : u = w := Subtype.ext (hu.trans hw'.symm)
  subst u
  let G := (normal R.M R.b.emb x).subtype.comp (R.b.iso x).symm.toLinearMap
  have eq : (matrix T w D).det =
      (heightFirst s (padded (endFrame R x b) (1 : Square c.pad))).det := by
    apply det_compare (A := A) R.dim c.spatial (c.sourceStage.symm.trans hc.1)
      c.endStage hy (R.b.size x) (dim_eq T (T.label w)) s
      (fun i => derivative R.M R.b.emb x (b i)) G
      (fun i => D (Pi.basisFun ℝ _ i)) (T.lift w) h0 ht
    intro v a q
    obtain ⟨f,hf,heq⟩ := hl v a q
    exact ⟨f,hf.trans (inv_id hc _ _),heq⟩
  rw [eq,endFrame_sign R x b c.pad s hs,hy]
  have sq : chartSign A (R.f x) * chartSign A (R.f x) = 1 := by
    unfold chartSign
    dsimp only
    split <;> norm_num
  rw [mul_assoc, mul_assoc, sq, mul_one]

end IndexGeometry.TOP08.Surgery.CollarDeterminant
