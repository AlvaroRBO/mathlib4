import Mathlib.CategoryTheory.Monad.Basic
import Mathlib.Data.Opposite

universe u u' v v'

open Opposite

namespace Multiquiver

instance : Monad List  where
  pure := List.pure
  bind := List.bind

class MultiQuiver (V : Type u) where
  /-- The type of vertices/operation/Multimorphisms between a given multiple sources and target. -/
  MHom : (List V) → V → Type v

infixr:10 " m⟶ " => MultiQuiver.MHom

structure PreMultifunctor (V : Type u) [MultiQuiver V] (W : Type u') [MultiQuiver W] where
  /-- The action of a (pre)functor on vertices/objects. -/
  obj : V → W
  /-- The action of a (pre)functor on edges/arrows/morphisms. -/
  map : ∀ {X : List V} {Y : V}, (MultiQuiver.MHom X Y) → (MultiQuiver.MHom (List.map obj X) (obj Y))

namespace PreMultiFunctor

lemma mk_obj {V W : Type*} [MultiQuiver V] [MultiQuiver W] {obj : V → W} {map} {X : V} :
    (PreMultifunctor.mk obj map).obj X = obj X := rfl

lemma mk_map {V W : Type*} [MultiQuiver V] [MultiQuiver W] {obj : V → W} {map} {X : List V}{Y : V}
    {f : X m⟶ Y} : (PreMultifunctor.mk obj map).map f = map f := rfl

def equalityToListEquality {V W : Type*} (F G : V → W) (X : List V) (h : ∀ a, F a = G a)  :
    List.map F X = List.map G X := by
  simp only [List.map_inj_left]
  intro v _
  exact h v

@[ext (iff := false)]
theorem ext {V : Type*} [MultiQuiver V] {W : Type*} [MultiQuiver W] {F G : PreMultifunctor V W}
    (h_obj : ∀ X, F.obj X = G.obj X)
    (h_map : ∀ (X : List  V) (Y : V) (f : X m⟶ Y),
    F.map f = Eq.recOn (equalityToListEquality F.obj G.obj X h_obj).symm
    (Eq.recOn (h_obj Y).symm (G.map f))) : F = G := by
  obtain ⟨F_obj, _⟩ := F
  obtain ⟨G_obj, _⟩ := G
  obtain rfl : F_obj = G_obj := by
    ext X
    apply h_obj
  congr
  funext X Y f
  simpa using h_map X Y f

-- Eq.recOn (equalityToListEquality h_obj Y).symm (Eq.recOn (h_obj X).symm (G.map f)))
-- Eq.recOn (h_obj X).symm

/-- The identity morphism between quivers. -/
@[simps]
def id (V : Type*) [MultiQuiver V] : PreMultifunctor V V where
  obj X := X
  map {X Y} f := by
    simp only [List.map_id_fun']
    simp only [id_eq]
    exact f

instance (V : Type*) [MultiQuiver V] : Inhabited (PreMultifunctor V V) :=
  ⟨id V⟩

lemma list_functoriality {U : Type*} [MultiQuiver U] {V : Type*} [MultiQuiver V]
     {W : Type*} [MultiQuiver W](F : PreMultifunctor U V) (G : PreMultifunctor V W) (X : List U) :
    List.map G.obj (List.map F.obj X) = List.map (fun Y ↦ G.obj (F.obj Y)) X := by
  simp [List.map_map]

/-- Composition of morphisms between quivers. -/
@[simps]
def comp {U : Type*} [MultiQuiver U] {V : Type*} [MultiQuiver V] {W : Type*} [MultiQuiver W]
    (F : PreMultifunctor U V) (G : PreMultifunctor V W) : PreMultifunctor U W where
  obj X := G.obj (F.obj X)
  map f := by
    dsimp
    rw [← list_functoriality]
    exact (G.map (F.map f))

@[simp]
theorem comp_id {U V : Type*} [MultiQuiver U] [MultiQuiver V] (F : PreMultifunctor U V) :
    comp F (id _) = F := by
  refine ext (congrFun rfl) ?h_map
  intro X Y f
  simp only [comp_obj]
  simp only [id_obj]
  simp only [comp_map]
  simp only [id_map]
  simp only [eq_mpr_eq_cast]
  simp only [cast_cast]
  simp only [cast_eq]
  simp only [id_eq]


-- Eq.symm (id.proof_1 U) : (X m⟶ Y) = (List.map (fun X ↦ X) X m⟶ Y)
-- cast (X m⟶ Y) (List.map (fun X ↦ X) X m⟶ Y) ⋯ f : List.map (fun X ↦ X) X m⟶ Y
@[simp]
lemma Post_comp {U V : Type*} [MultiQuiver U] [MultiQuiver V] (F : PreMultifunctor U V)
    (X : List U) (Y : U) : ((List.map F.obj X m⟶ F.obj Y) =
    (List.map F.obj (List.map (fun X ↦ X) X) m⟶ F.obj Y)) :=
    by
      simp only [List.map_id_fun', id_eq]


@[simp]
lemma map_cast_rev {U V : Type*} [MultiQuiver U] [MultiQuiver V] (F : PreMultifunctor U V)
    (X : List U) (Y : U) (f : X m⟶ Y) (h : (X m⟶ Y) = (List.map (fun X ↦ X) X m⟶ Y)) :
    F.map (cast h f) = cast (Post_comp F X Y) (F.map f) := by
    refine eq_cast_iff_heq.mpr ?_
    sorry



@[simp]
theorem id_comp {U V : Type*} [MultiQuiver U] [MultiQuiver V] (F : PreMultifunctor U V) :
    comp (id _) F = F := by
  refine ext (congrFun rfl) ?h_map
  intro X Y f
  simp only [comp_obj, id_obj, comp_map, id_map]
  simp only [id_eq]
  simp only [eq_mpr_eq_cast]
  simp only [map_cast_rev, cast_cast, cast_eq]



@[simp]
theorem comp_assoc {U V W Z : Type*} [MultiQuiver U] [MultiQuiver V] [MultiQuiver W] [MultiQuiver Z]
    (F : PreMultifunctor U V) (G : PreMultifunctor V W) (H : PreMultifunctor W Z) :
    comp (comp F G) H = comp F (comp G H) := by
    refine ext (congrFun rfl) ?h_map
    intro X Y f
    simp only [comp_obj, comp_map, eq_mpr_eq_cast, id_eq, cast_cast]
    dsimp?


end PreMultiFunctor
end Multiquiver
