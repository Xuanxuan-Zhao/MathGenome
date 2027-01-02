import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.Forcing
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.ForceTruth
import Mathlib.ModelTheory.ElementaryMaps

open JointFoundations.FND02 JointFoundations.FND02.Core
open PC2D1.FND06.ForceData PC2D1.FND06.ForceAtomic
open FirstOrder FirstOrder.Language
universe u
namespace PC2D1.FND06.Forcing

theorem setCase : Expected.setCase.{u} := extensionTheorem.{u}

theorem minimality : Expected.minimality.{u} := by
  rintro W P R o G _ _ U h sub hg y ⟨x,hx,_,v⟩
  let : Nonempty U := ⟨⟨G,hg⟩⟩
  have H : modelsZF (rel U) := h.2.2
  obtain ⟨N,k⟩ := recognition.{u}
  have l := (k (rel U) H).1
  have ab := (namesAgree (rel U) Subtype.val Subtype.val_injective (fun _ _ => Iff.rfl)
    (fun a z hz => ⟨⟨z,h.2.1 z _ hz a.property⟩,rfl⟩) H N l).2.2.2.1
  obtain ⟨b,hb,_⟩ := (l.2.2.2.2.1 ⟨G,hg⟩).1 ⟨x,sub hx⟩
  have e := ((API.nameLaws.2.2.2.2.1 G).1 x).unique ((ab _ _ b).mp hb) v
  exact e ▸ b.property

private theorem hull (I : ℕ → Type)
    (F : ∀ n, I n → (Fin n → ZFSet.{u}) → ZFSet.{u} → Prop) (s : ZFSet.{u}) :
    ∃ D : ZFSet.{u}, s ⊆ D ∧ transSet Vmem D ∧
      ∀ n i x, (∀ j, x j ∈ D) → (∃ y, F n i x y) → ∃ y ∈ D, F n i x y := by
  classical
  let pick := fun n i x => if h : ∃ y, F n i x y then h.choose else ∅
  let step := fun a : ZFSet.{u} => a ∪ ZFSet.sUnion a ∪
    ZFSet.range (fun t : Σ n, I n × (Fin n → ↥a) =>
      pick t.1 t.2.1 (Subtype.val ∘ t.2.2))
  let A : ℕ → ZFSet.{u} := Nat.rec s (fun _ => step)
  have mono : Monotone A := monotone_nat_of_le_succ fun _ _ h =>
    ZFSet.mem_union.mpr (.inl (ZFSet.mem_union.mpr (.inl h)))
  let D := ZFSet.sUnion (ZFSet.range A)
  have mem (x) : x ∈ D ↔ ∃ n, x ∈ A n := by
    simp [D, ZFSet.mem_sUnion, ZFSet.mem_range]
  refine ⟨D,fun x h => (mem x).mpr ⟨0,h⟩,?_,?_⟩
  · intro a ha x hx
    obtain ⟨n,hn⟩ := (mem a).mp ha
    exact (mem x).mpr ⟨n+1,ZFSet.mem_union.mpr (.inl
      (ZFSet.mem_union.mpr (.inr (ZFSet.mem_sUnion.mpr ⟨a,hn,hx⟩))))⟩
  intro n i x hx h
  choose f hf using fun j => (mem _).mp (hx j)
  let k := Finset.univ.sup f
  let t : Fin n → ↥(A k) := fun j =>
    ⟨x j,mono (show f j ≤ k from Finset.le_sup (Finset.mem_univ j)) (hf j)⟩
  refine ⟨pick n i x,(mem _).mpr ⟨k+1,ZFSet.mem_union.mpr (.inr
    (ZFSet.mem_range.mpr ⟨⟨n,i,t⟩,rfl⟩))⟩,?_⟩
  simpa only [pick, dite_eq_left h] using h.choose_spec

private abbrev Test (n : ℕ) := L.BoundedFormula Empty (n+1)

private def witness (W : Set ZFSet.{u}) (n : ℕ) (φ : Test n)
    (x : Fin n → ZFSet.{u}) (y : ZFSet.{u}) : Prop :=
  letI := Core.interpret (rel W)
  ∃ v : Fin n → W, Subtype.val ∘ v = x ∧
    ∃ b : W, b.val = y ∧ φ.Realize default (Fin.snoc v b)

private theorem reflectSentences (W : Set ZFSet.{u}) (D : ZFSet.{u})
    (h : ∀ n φ x, (∀ j, x j ∈ D) → (∃ y, witness W n φ x y) →
      ∃ y ∈ D, witness W n φ x y) (M : ZFSet.{u})
    (hm : ∀ x, x ∈ M ↔ x ∈ D ∧ x ∈ W) (σ : L.Sentence) :
    Core.inside Vmem M.toSet σ default ↔ Core.inside Vmem W σ default := by
  let := Core.interpret (rel M.toSet)
  let := Core.interpret (rel W)
  let f : M.toSet ↪[L] W :=
    { toFun := fun a => ⟨a.val,((hm _).mp a.property).2⟩
      inj' := fun _ _ e => Subtype.ext (congrArg (fun z : W => z.val) e)
      map_fun' := fun g => nomatch g
      map_rel' := fun _ _ => Iff.rfl }
  suffices Nonempty (M.toSet ↪ₑ[L] W) from this.some.map_sentence σ
  refine ⟨f.toElementaryEmbedding ?_⟩
  intro n φ x a ha
  obtain ⟨y,hy,v,hv,b,rfl,hb⟩ := h n φ (Subtype.val ∘ (f ∘ x))
    (fun j => ((hm _).mp (x j).property).1) ⟨a.val,f ∘ x,rfl,a,rfl,ha⟩
  have e : v = f ∘ x := funext fun j => Subtype.ext (congrFun hv j)
  subst v
  exact ⟨⟨b.val,(hm _).mpr ⟨hy,b.property⟩⟩,hb⟩

private theorem groundModel (W : Set ZFSet.{u}) (h : ground W) :
    Core.transitiveClass Vmem W ∧ ∀ σ ∈ Core.ZFC, Core.inside Vmem W σ default := by
  rcases h with ⟨M,rfl,h⟩ | ⟨c,rfl,h⟩
  · exact h.2
  refine ⟨h.1,?_⟩
  intro σ hs
  apply (Relativize.parameters Vmem c σ default).mp
  have e : Subtype.val ∘ (default : Empty → Core.classSet Vmem c) =
      (Empty.elim : Empty → ZFSet.{u}) := by funext i; cases i
  rw [e]
  exact h.2.2 σ hs

private theorem setExtension (M P R o G : ZFSet.{u}) (h : setGround M)
    (pm : P ∈ M) (rm : R ∈ M) (pos : Core.Forcing.isForcing Vmem P R o)
    (gen : generic M.toSet P R G) :
    ∃ N : ZFSet.{u}, (∀ y, y ∈ N ↔ y ∈ extension M.toSet P G) ∧
      setGround N ∧ M ⊆ N ∧ G ∈ N ∧ ∀ y, isOrdSet Vmem y → (y ∈ N ↔ y ∈ M) := by
  let : Nonempty ↥M := ⟨⟨P,pm⟩⟩
  obtain ⟨C,l,t,_⟩ := extensionTheorem.{u}
  obtain ⟨facts,ax⟩ := t M (fun a ha x hx => h.2.1 x a hx ha)
    (fun σ hs => h.2.2 σ (Set.mem_insert_of_mem _ hs))
  obtain ⟨N,hn,tr,sub,hg,ord⟩ := facts P R o G pm rm pos gen.1
  let : Nonempty ↥N := ⟨⟨G,hg⟩⟩
  obtain ⟨zf,ac⟩ := ax ⟨P,pm⟩ ⟨R,rm⟩ o G pos gen N hn
  refine ⟨N,?_,⟨⟨G,hg⟩,fun x a hx ha => tr a ha x hx,?_⟩,sub,hg,ord⟩
  · intro y
    exact (Preservation.changeExt l API.nameLaws hn y).trans
      (exists_congr fun x => and_congr_right' (and_congr (API.nameLaws.1 P x) Iff.rfl))
  intro σ hs
  rcases Set.mem_insert_iff.mp hs with rfl | hs
  · exact ac (h.2.2 _ (Set.mem_insert ..))
  exact zf σ hs

/-- Close in the ambient universe under witnesses for both structures, valuation,
and a choice of ground name for each value. The last two operations make
intersection with the hull commute with generic extension. -/
private theorem localExtension (W : Set ZFSet.{u}) (P R o G z : ZFSet.{u})
    (h : forcing W P R o) (g : generic W P R G) :
    ∃ D : ZFSet.{u}, z ∈ D ∧ transSet Vmem D ∧
      (∀ y ∈ D, y ∈ W → y ∈ extension W P G) ∧ G ∈ extension W P G ∧
      (∀ y ∈ D, isOrdSet Vmem y → y ∈ extension W P G → y ∈ W) ∧
      (∀ y ∈ D, y ∈ extension W P G → ∀ x ∈ y, x ∈ extension W P G) ∧
      ∀ σ ∈ Core.ZFC, Core.inside Vmem (extension W P G) σ default := by
  let U := extension W P G
  let I := fun n => Test n ⊕ Test n ⊕ (Bool × Fin n)
  let F : ∀ n, I n → (Fin n → ZFSet.{u}) → ZFSet.{u} → Prop :=
    fun n i x y => match i with
    | .inl φ => witness W n φ x y
    | .inr (.inl φ) => witness U n φ x y
    | .inr (.inr (false,j)) => valuation G (x j) y
    | .inr (.inr (true,j)) => y ∈ W ∧ name P y ∧ valuation G y (x j)
  obtain ⟨D,sub,tr,cl⟩ := hull I F (insert z {P,R})
  obtain ⟨tw,aw⟩ := groundModel W h.1
  let M := ZFSet.sep (fun x => x ∈ W) D
  have hm (x) : x ∈ M ↔ x ∈ D ∧ x ∈ W := ZFSet.mem_sep
  have pm : P ∈ M := (hm _).mpr ⟨sub (by simp),h.2.1⟩
  have rm : R ∈ M := (hm _).mpr ⟨sub (by simp),h.2.2.1⟩
  have m : setGround M := by
    refine ⟨⟨P,pm⟩,?_,?_⟩
    · intro x y hx hy
      obtain ⟨yd,yw⟩ := (hm y).mp hy
      exact (hm _).mpr ⟨tr y yd x hx,tw x y hx yw⟩
    intro σ hs
    exact (reflectSentences W D (fun n φ => cl n (.inl φ)) M hm σ).mpr (aw σ hs)
  have gm : generic M.toSet P R G :=
    ⟨g.1,fun d hd => g.2 d ((hm d).mp hd).2⟩
  obtain ⟨N,hn,n,mn,gn,ord⟩ := setExtension M P R o G m pm rm h.2.2.2 gm
  have eq (y) : y ∈ N ↔ y ∈ D ∧ y ∈ U := by
    rw [hn]
    constructor
    · rintro ⟨x,hx,nx,v⟩
      obtain ⟨xd,xw⟩ := (hm x).mp hx
      obtain ⟨a,ad,va⟩ := cl 1 (.inr (.inr (false,0))) (fun _ => x)
        (fun _ => xd) ⟨y,v⟩
      have e := ((API.nameLaws.2.2.2.2.1 G).1 x).unique va v
      exact ⟨e ▸ ad,x,xw,nx,v⟩
    rintro ⟨yd,yu⟩
    obtain ⟨x,xd,xw,nx,v⟩ := cl 1 (.inr (.inr (true,0))) (fun _ => y) (fun _ => yd) yu
    exact ⟨x,(hm x).mpr ⟨xd,xw⟩,nx,v⟩
  refine ⟨D,sub (by simp),tr,fun y yd yw => ((eq y).mp (mn ((hm y).mpr ⟨yd,yw⟩))).2,
    ((eq G).mp gn).2,?_,?_,?_⟩
  · intro y yd hy yu
    exact ((hm y).mp ((ord y hy).mp ((eq y).mpr ⟨yd,yu⟩))).2
  · intro y yd yu x hx
    exact ((eq x).mp (n.2.1 x y hx ((eq y).mpr ⟨yd,yu⟩))).2
  intro σ hs
  exact (reflectSentences U D (fun k φ => cl k (.inr (.inl φ))) N eq σ).mp (n.2.2 σ hs)

theorem preservation : Expected.preservation.{u} := by
  intro W P R o G h g
  have loc := localExtension W P R o G
  obtain ⟨_,_,_,_,hg,_,_,ax⟩ := loc G h g
  have inc : W ⊆ extension W P G := by
    intro x hx
    obtain ⟨_,xd,_,i,_⟩ := loc x h g
    exact i x xd hx
  refine ⟨⟨⟨G,hg⟩,?_,ax⟩,inc,hg,?_⟩
  · intro x y hx hy
    obtain ⟨_,yd,_,_,_,_,t,_⟩ := loc y h g
    exact t y yd hy x hx
  intro y hy
  obtain ⟨_,yd,_,_,_,ord,_⟩ := loc y h g
  exact ⟨ord y yd hy,fun hw => inc hw⟩

end PC2D1.FND06.Forcing
