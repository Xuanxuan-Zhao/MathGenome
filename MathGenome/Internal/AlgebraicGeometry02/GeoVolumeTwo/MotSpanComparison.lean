import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotSpanComparison
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotSpanEdges
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotMappingPointwise

open CategoryTheory SSet MonoidalCategory MonoidalClosed
open scoped Simplicial
noncomputable section
universe u
namespace GeoVolumeTwo.MotSpanComparison
open Mot Mot.Motivic Mot.Relations MotSpanEdges MotFiltered.Pieces

abbrev srcV : Vertex Span.{u} := (branch 2 (by decide)).app _ (endpoint 0)
abbrev leftV := squareEnd.{u} 2 (by decide)
abbrev rightV := squareEnd.{u} 1 (by decide)

def leftE : Edge srcV.{u} leftV := unitEdge.map (branch 2 (by decide))
def rightE : Edge srcV.{u} rightV := by
  have eq : srcV.{u} = (branch 1 (by decide)).app _ (endpoint 0) := by
    apply Subtype.ext
    apply stdSimplex.obj₀Equiv.injective
    rfl
  let e := unitEdge.map (branch.{u} 1 (by decide))
  exact Edge.mk e.edge (e.src_eq.trans eq.symm) e.tgt_eq

lemma casesV (z : Vertex Span.{u}) : z = srcV ∨ z = leftV ∨ z = rightV := by
  generalize hh : stdSimplex.obj₀Equiv z.val = i
  fin_cases i
  · left
    exact Subtype.ext (stdSimplex.obj₀Equiv.injective hh)
  · right; left
    exact Subtype.ext (stdSimplex.obj₀Equiv.injective hh)
  · right; right
    exact Subtype.ext (stdSimplex.obj₀Equiv.injective hh)

lemma spanSmall : Small.{u} Span.{u}.N := by infer_instance

variable {F : Span ⟶ Spaces.{u}} {c d : Vertex (cocones F)}
lemma legEq {i : Vertex Span.{u}} {l : Edge (F.app _ i) (apex F d)}
    (h : Filtered.Leg d i l) : l.edge = component (legs F d) i := by
  unfold component
  rw [← SSet.const_comp,uncurry_natural_left]
  rw [h]
  change _ = (Filtered.prism d).app _ (stdSimplex.objEquiv.symm (𝟙 ⦋1⦌),Span.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op i)
  rw [show SimplexCategory.const ⦋1⦌ ⦋0⦌ 0 = SimplexCategory.σ 0 by decide]
  rfl

lemma pushoutCongr {W U V T W' U' V' : Vertex Spaces.{u}}
    (a : Edge W U) (b : Edge W V) (j : Edge U T) (p : Edge V T)
    (a' : Edge W' U') (b' : Edge W' V') (j' : Edge U' T) (p' : Edge V' T)
    (ha : a.edge = a'.edge) (hb : b.edge = b'.edge)
    (hj : j.edge = j'.edge) (hp : p.edge = p'.edge)
    (h : IsPushout (onComponents a') (onComponents b') (onComponents j') (onComponents p')) :
    IsPushout (onComponents a) (onComponents b) (onComponents j) (onComponents p) := by
  have hw := a.src_eq.symm.trans ((congrArg (Spaces.δ 1) ha).trans a'.src_eq)
  have hu := j.src_eq.symm.trans ((congrArg (Spaces.δ 1) hj).trans j'.src_eq)
  have hv := p.src_eq.symm.trans ((congrArg (Spaces.δ 1) hp).trans p'.src_eq)
  subst W' U' V'
  rwa [Edge.ext ha,Edge.ext hb,Edge.ext hj,Edge.ext hp]

lemma canonicalPushout (hd : DiscretePushout d)
    (l : ∀ i, Edge (F.app _ i) (apex F d)) (hl : ∀ i, Filtered.Leg d i (l i)) :
    Truncated (Filtered.Obj (apex F d)) ∧
    IsPushout (onComponents (leftE.map F)) (onComponents (rightE.map F))
      (onComponents (l leftV)) (onComponents (l rightV)) := by
  obtain ⟨W,U,V,T,a,b,j,p,_,_,_,ht,rfl,ha,hb,hj,hp,_,h⟩ := hd
  refine ⟨ht,pushoutCongr _ _ _ _ a b j p ?_ ?_ ((legEq (hl _)).trans hj)
    ((legEq (hl _)).trans hp) h⟩
  · exact ha
  · exact hb

lemma comparisonBijective {W U V T C : Type u}
    {a : W ⟶ U} {b : W ⟶ V} {j : U ⟶ T} {p : V ⟶ T} (h : IsPushout a b j p)
    (s : U ⟶ C) (t : V ⟶ C) (q : C ⟶ T)
    (w : a ≫ s = b ≫ t) (l : s ≫ q = j) (r : t ≫ q = p)
    (joint : ∀ z : C, (∃ x, s x = z) ∨ (∃ y, t y = z)) :
    Function.Bijective q := by
  obtain ⟨g,u,v⟩ := h.exists_desc s t w
  have e : g ≫ q = 𝟙 T := h.hom_ext
    (by rw [← Category.assoc,u,l,Category.comp_id])
    (by rw [← Category.assoc,v,r,Category.comp_id])
  have f : q ≫ g = 𝟙 C := by
    ext z
    rcases joint z with ⟨x,rfl⟩ | ⟨y,rfl⟩
    · exact ConcreteCategory.congr_hom
        (show s ≫ q ≫ g = s ≫ 𝟙 C by rw [← Category.assoc,l,u,Category.comp_id]) x
    · exact ConcreteCategory.congr_hom
        (show t ≫ q ≫ g = t ≫ 𝟙 C by rw [← Category.assoc,r,v,Category.comp_id]) y
  exact ⟨Function.LeftInverse.injective (g := g) (fun x => ConcreteCategory.congr_hom f x),
    fun y => ⟨g y, ConcreteCategory.congr_hom e y⟩⟩

lemma apexBijective (hc : Mot.IsColimit F c) (hd : DiscretePushout d)
    (m : 𝟙_ SSet ⟶ mappingSpace c d) :
    Truncated (Filtered.Obj (apex F d)) ∧
    Function.Bijective (onComponents (apexEdge F m)) := by
  obtain ⟨l,hl⟩ := MotFiltered.coconeLegs c
  obtain ⟨r,hr⟩ := MotFiltered.coconeLegs d
  obtain ⟨ht,h⟩ := canonicalPushout hd r hr
  refine ⟨ht,comparisonBijective h (onComponents (l leftV)) (onComponents (l rightV))
    _ ?_ ?_ ?_ ?_⟩
  · ext z
    exact (legRelation c leftE _ _ (hl _) (hl _) z).trans
      (legRelation c rightE _ _ (hl _) (hl _) z).symm
  · ext z
    exact piLegs F leftV m _ _ (hl _) (hr _) z
  · ext z
    exact piLegs F rightV m _ _ (hl _) (hr _) z
  · intro z
    obtain ⟨i,x,rfl⟩ := componentSurj F spanSmall c hc l hl z
    rcases casesV i with rfl | rfl | rfl
    · exact Or.inl ⟨_,legRelation c leftE _ _ (hl _) (hl _) x⟩
    · exact Or.inl ⟨x,rfl⟩
    · exact Or.inr ⟨x,rfl⟩

open MotMappingCore MotMappingCore.Pointwise

theorem comparison (F : Span ⟶ Spaces.{u}) (c d : Vertex (cocones F))
    (hc : Mot.IsColimit F c) (ht : Truncated (Filtered.Obj (apex F c)))
    (hd : DiscretePushout d) : Mot.IsColimit F d := by
  have := MotMappingCore.spaces.{u}.1
  have := MotMappingCore.exponentials.2 Span Spaces.{u}
  have : (cocones F).Quasicategory := pathsQuasi _ _
  obtain ⟨m,_⟩ := MotMappingPointwise.obtainArrow (hc d)
  obtain ⟨hu,hb⟩ := apexBijective hc hd m
  have hg := (good_iff (apexEdge F m)).mpr (edgeIso _ ht hu hb)
  refine MotMappingPointwise.moveInitial (x := c) (y := d) (m ≫ forgetEndpoints c d)
    (Mot.MappingUniversal.mem m).1 (Mot.MappingUniversal.mem m).2 ?_ hc
  exact MotMappingPointwise.pathsGood (f := fixedDiagram F) (g := diagonal Span Spaces) _ hg

end GeoVolumeTwo.MotSpanComparison
